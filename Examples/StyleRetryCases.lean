import Examples.StyleRetryWork
import Examples.StyleBatchCases

namespace StyleRepair.Publication.Exact
open Durability Durability.Publication Shared

def many : Program := repeated late 16
def ticket := request many
def offer := pack many
def ready := (publish [] ticket offer .beforeAck).2

example : publish [] ticket offer .beforeAck = (.submitted .interrupted, [saved ticket]) := by
  rw [publish_eq, offer, show many = ticket.payload from rfl, honest]
  rfl

-- Even an equal capture and an existing identity do not justify a new
-- offer. Metadata and content still need independent checks.
def corrupt := { offer with rows := offer.rows.set 15 (.named, none) }

example : (profile false ready ticket corrupt .complete) = (.refused .content, {}) ∧
    (profile false ready ticket { offer with rows := [] } .complete) =
      (.refused .metadata, {}) := by decide

example : profile true ready ticket offer .complete =
    (.submitted .replayed, ⟨1,64,16,1024⟩) ∧
    profile false ready ticket offer .complete =
    (.submitted .replayed, ⟨1,64,0,0⟩) := by decide

example : (profileRead ready ticket.key).2 = ⟨1,16,16,0⟩ ∧
    (profileRead [] ticket.key).2 = ⟨0,0,0,0⟩ := by decide

-- A different owner capture may have the same offered rows.
example : profile false ready (request { many with service := true }) offer .complete =
    (.submitted .conflict, ⟨1,64,0,0⟩) := by decide

example : store [ticket] ticket offer .complete = (.submitted .replayed, [ticket]) := by
  decide

example : reconstruct [ticket] ticket.key = read ready ticket.key :=
  reconstruct_eq [saved ticket] ticket.key

example : read two again.key = some (compile shifted, [(7, .oldSpelling)]) := by
  rw [read_eq]
  decide

example : (profileRead two again.key).2 = ⟨2,5,5,1⟩ ∧
    (profileRead two (8,2)).2 = ⟨2,0,0,0⟩ := by decide

example : read linkedLog (request relink).key = some (report relink (compile relink)) ∧
    offline false (blocks (saved (request relink)).payload) = none ∧
    execute true false (blocks (saved (request relink)).payload) = direct relink false ∧
    execute false false (blocks (saved (request relink)).payload) ≠ direct relink false :=
  ⟨by decide, target_eq (saved (request relink)).payload false,
    execute_eq (saved (request relink)).payload false, by decide⟩

-- Applying a historically correct block list to a new use site is unsound.
example :
    let s := (saved first).payload
    execute shadow.service false (blocks s) ≠ direct shadow false ∧
    (build shadow (restore s)).blocks = compile shadow :=
  ⟨by decide, (build_correct _ (restore_sound _)).2⟩

-- Mere cached output agreement does not force equal receipt rows.
example :
    let a : List (Incremental.Pass.Row Query IR) := [⟨.blue, some (.fixed true), .cold⟩]
    let b : List (Incremental.Pass.Row Query IR) :=
      [⟨.lookup named.scope, some (.fixed true), .cold⟩]
    Incremental.Pass.Valid resolve (discover named) a ∧
    Incremental.Pass.Valid resolve (discover named) b ∧
    a.map Incremental.Pass.Row.key ≠ b.map Incremental.Pass.Row.key := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, by decide⟩ <;>
    intro r hr <;> cases List.mem_singleton.mp hr <;> rfl

def attempts : List Attempt :=
  [⟨first, packet, .beforeAck⟩,
   ⟨first, { packet with rows := [] }, .complete⟩,
   ⟨first, packet, .complete⟩,
   ⟨request shifted, packet, .complete⟩,
   ⟨again, packet, .complete⟩]

example : runAll store [] attempts =
    ([.submitted .interrupted, .refused .metadata, .submitted .replayed,
      .submitted .conflict, .submitted .published], [first, again]) :=
  (store_history [] attempts).trans (by decide)

example : (Receipt.captures discover resolve).decode
      ((Receipt.captures discover resolve).encode ready) = some ready :=
  SquareKit.Codec.roundtrip _ _

-- Recovery connects the two read routes to the actual retained-cell trace.
theorem restored_read (q : Record Program) :
    ∃ s ∈ targetBehaviors (commitEvents (saved q) ++
        .acknowledge (saved q) :: restartEvents (saved q)),
      ∃ h, s.cache = some h ∧
        read h q.key = some (report q.payload (compile q.payload)) ∧
        reconstruct (h.map Receipt.strip) q.key = read h q.key := by
  obtain ⟨s, run, up⟩ := recovered_once (saved q)
  exact ⟨s, run, _, up, read_ack run up, reconstruct_eq _ _⟩

end StyleRepair.Publication.Exact

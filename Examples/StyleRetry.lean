import Applications.Durability.Receipt
import Examples.StyleBatch

namespace StyleRepair.Publication.Exact
open Durability Durability.Publication Shared

/-- Admission stays ahead of history lookup, even on duplicate delivery. -/
def publish (h : Log) (q : Record Program) (w : Packet) (c : Cut) : Decision × Log :=
  match checker.check q w with
  | .error reason => (.refused reason, h)
  | .ok e =>
    let t := Receipt.submitInput h e c
    (.submitted t.status, t.history)

theorem publish_eq (h : Log) (q : Record Program) (w : Packet) (c : Cut) :
    publish h q w c = deliver h q w c := by
  unfold publish deliver
  cases checker.check q w with
  | error => rfl
  | ok e => simp only [Receipt.submitInput_eq]

abbrev Journal := List (Record Program)

/-- The same request with only a capture journal available. -/
def store (j : Journal) (q : Record Program) (w : Packet) (c : Cut) : Decision × Journal :=
  match checker.check q w with
  | .error reason => (.refused reason, j)
  | .ok e =>
    let t := submit j (Receipt.strip e) c
    (.submitted t.status, t.history)

theorem store_eq (h : Log) (q : Record Program) (w : Packet) (c : Cut) :
    let t := publish h q w c
    store (h.map Receipt.strip) q w c = (t.1, t.2.map Receipt.strip) := by
  unfold publish store
  cases checker.check q w with
  | error => rfl
  | ok e =>
    dsimp only
    rw [Receipt.submit_strip]

structure Attempt where
  request : Record Program
  packet : Packet
  cut : Cut

def runAll {H : Type} (send : H → Record Program → Packet → Cut → Decision × H)
    (h : H) : List Attempt → List Decision × H
  | [] => ([], h)
  | a :: rest =>
    let t := send h a.request a.packet a.cut
    let u := runAll send t.2 rest
    (t.1 :: u.1, u.2)

/-- Every reply is retained, including refusals before admission. -/
theorem store_history (h : Log) (xs : List Attempt) :
    let t := runAll deliver h xs
    runAll store (h.map Receipt.strip) xs = (t.1, t.2.map Receipt.strip) := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih =>
    simp only [runAll, store_eq, publish_eq, ih]

/-- Direct lowering is licensed only for the retained capture. -/
def blocks (s : Saved) := s.rows.map (fun r => emit r.2)

theorem blocks_eq (s : Saved) : blocks s = compile s.input := by
  simp [blocks, s.valid, produce, compile, List.map_map, Function.comp_def]

theorem execute_eq (s : Saved) (style : Bool) :
    execute s.input.service style (blocks s) = direct s.input style := by
  rw [blocks_eq, execute_compile]

theorem target_eq (s : Saved) (style : Bool) :
    offline style (blocks s) = offline style (compile s.input) := by rw [blocks_eq]

def read (h : Log) (key : Nat × Nat) :=
  (lookup key h).map fun e => report e.payload.input (blocks e.payload)

theorem read_eq (h : Log) (key : Nat × Nat) : read h key = replay h key := by
  unfold read replay
  cases lookup key h with
  | none => rfl
  | some e =>
    simp only [Option.map_some, blocks_eq,
      (build_correct e.payload.input (restore_sound e.payload)).2]

theorem read_ack {before after : List (Event Saved)} {q : Record Program} {s h}
    (run : s ∈ targetBehaviors (before ++ .acknowledge (saved q) :: after))
    (ready : s.cache = some h) :
    read h q.key = some (report q.payload (compile q.payload)) := by
  rw [read_eq, replay_ack run ready]

/-- Reconstruct only the requested result when the journal has no rows. -/
def reconstruct (j : Journal) (key : Nat × Nat) :=
  (lookup key j).map fun q =>
    report q.payload ((localRows q.payload).map (emit ∘ Prod.snd))

theorem reconstruct_eq (h : Log) (key : Nat × Nat) :
    reconstruct (h.map Receipt.strip) key = read h key := by
  rw [reconstruct, Receipt.lookup_strip, read]
  cases lookup key h with
  | none => rfl
  | some e =>
    simp [Receipt.strip, blocks_eq, localRows_eq, produce, compile,
      List.map_map, Function.comp_def]

end StyleRepair.Publication.Exact

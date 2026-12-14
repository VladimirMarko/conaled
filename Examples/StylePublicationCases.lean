import Examples.StylePublication

namespace StyleRepair.Publication
open Durability Durability.Publication Durability.Upgrade

def east : Host := ⟨31, false⟩
def west : Host := ⟨52, true⟩
def request (p : Program) : Record Program := ⟨8, 0, p⟩
def first := request expanded
def again : Record Program := ⟨8, 1, shifted⟩

def publish (cut : Cut) := receive [] first (send east expanded) cut
def committed := (publish .complete).2
def retry (cut : Cut) := receive (publish cut).2 first (send west expanded) .complete

example : publish .complete = (.submitted .published, [saved first]) := by
  exact receive_send [] first east .complete

example : publish .beforeCommit = (.submitted .interrupted, []) ∧
    publish .beforeAck = (.submitted .interrupted, [saved first]) := by decide

example : retry .beforeCommit = (.submitted .published, committed) ∧
    retry .beforeAck = (.submitted .replayed, committed) ∧
    retry .complete = (.submitted .replayed, committed) := ⟨rfl, rfl, rfl⟩

-- The same dependencies can serve a new request with a different report.
-- Reusing the original identity for that request conflicts.
example : receive committed (request shifted) (send west expanded) .complete =
    (.submitted .conflict, committed) ∧
    receive committed again (send west expanded) .complete =
      (.submitted .published, [saved first, saved again]) := by decide

def two := (receive committed again (send west expanded) .complete).2

example : replay two first.key = some (compile expanded, [(2, .oldSpelling)]) ∧
    replay two again.key = some (compile shifted, [(7, .oldSpelling)]) := by decide

/-- Losing the cache permits reconstruction. Losing the record cannot
preserve the conflict decision, even given both original programs. -/
example :
    let second := request shifted
    let d := send west shifted
    compile expanded = compile shifted ∧
    (receive (publish .beforeCommit).2 second d .complete).1 = .submitted .published ∧
    (receive (publish .beforeAck).2 second d .complete).1 = .submitted .conflict := by decide

-- The literal and the name produce the same resolved result. Their keys differ.
example : (discover literal).map resolve = (discover named).map resolve ∧
    receive [] (request named) (send east literal) .complete = (.refused .metadata, []) :=
  by decide

def substituted : Delivery := ⟨east, .inl [(.blue, some (.fixed false))]⟩

example : receive committed (request literal) substituted .complete =
    (.refused .content, committed) ∧
    receive committed first ⟨west, .inr (1, [])⟩ .complete = (.malformed, committed) ∧
    receive committed first ⟨east, .inl []⟩ .complete = (.refused .metadata, committed) :=
  ⟨rfl, rfl, rfl⟩

def restored : Run :=
  match lookup first.key committed with
  | none => cold
  | some e => restore e.payload

def warm := build expanded cold

example : warm.counts = (⟨5,0,0,5⟩, ⟨5,0,0,5⟩) ∧
    (build shifted warm).counts = (⟨5,5,0,0⟩, ⟨5,5,0,0⟩) ∧
    (build shifted restored).counts = (⟨5,5,0,0⟩, ⟨5,0,0,5⟩) ∧
    (build imported restored).counts = (⟨5,5,1,0⟩, ⟨5,0,0,5⟩) := by decide

example : (build shifted warm).blocks = compile shifted :=
  (build_correct shifted (build_correct expanded cold_sound).1).2

example : (report shifted (build shifted restored).blocks).2 = [(7, .oldSpelling)] ∧
    (report unbound (build unbound restored).blocks).2 =
      [(2, .oldSpelling), (4, .unbound)] := by decide

example : (build imported restored).blocks = compile imported ∧
    direct expanded false = direct imported false ∧ direct expanded true ≠ direct imported true :=
  by decide

example : (build relink restored).blocks = compile expanded ∧
    execute true false (build relink restored).blocks ≠ execute false false (compile expanded) :=
  by decide

-- No service target versus the old convention that service always returns false.
example : offline false (compile relink) = none ∧
    execute false false (compile relink) ≠ direct relink false := by decide

example : offline false (compile shorter) = some (direct shorter false) :=
  (offline_correct _ shorter.service false (by decide)).trans
    (congrArg some (execute_compile shorter false))

-- A volatile producer can transcode the offer before any history exists.
example : (convert (chronological Pair) (newestFirst Pair)
      (produce discover resolve expanded)).map (fun c => Delivery.mk west (.inr c)) =
    some (send west expanded) := rfl

abbrev legacy := chronological (Record Saved)
abbrev current := newestFirst (Record Saved)

def migrate (h : Log) (stops : List Stop) :=
  stops.foldl (fun i stop => upgrade legacy current stop i) (.inl h)

example : migrate two [.duringCopy] = .inl two ∧
    migrate two [.duringCopy, .afterSwitch] = .inr (2, [saved again, saved first]) :=
  ⟨rfl, upgrade_complete legacy current two⟩

theorem resume (stops : List Stop) :
    (read legacy current (migrate committed stops)).map
      (fun h => receive h again (send west shifted) .complete) =
        some (.submitted .published, two) := by
  unfold migrate
  rw [read_restarts]
  rfl

/-- One witness joins the concrete cell execution, recovery of the
historical report and retry under an arbitrary sequence of upgrade cuts. -/
theorem connected (q : Record Program) (stops : List Stop) :
    ∃ s ∈ targetBehaviors (commitEvents (saved q) ++
        .acknowledge (saved q) :: restartEvents (saved q)),
      ∃ h, s.cache = some h ∧
        replay h q.key = some (report q.payload (compile q.payload)) ∧
        (read legacy current (migrate h stops)).map
          (fun xs => submit xs (saved q) .complete) = some ⟨.replayed, h⟩ := by
  obtain ⟨s, run, ready⟩ := recovered_once (saved q)
  exact ⟨s, run, _, ready, replay_ack run ready, retry_after_upgrade run ready stops⟩

-- A substitute can agree on every execution but change the exact block.
example :
    let p : Program := { lines := [⟨.stamp, []⟩] }
    let replacement : IR := some (.branch false true)
    (∀ service style,
      execute service style (compile p) = execute service style [emit replacement]) ∧
    compile p ≠ [emit replacement] ∧
    receive [] (request p) ⟨west, .inr (1, [(.stamp, replacement)])⟩ .complete =
      (.refused .content, []) := by
  refine ⟨fun _ style => ?_, by decide, rfl⟩
  cases style <;> rfl

/-- The legacy runtime binds the service to plain regardless of the request.
Even a successful format upgrade cannot reconcile this convention with
the caller-supplied service for all requests. -/
def historicalRun (dynamicService : Bool) (h : Log) (key : Nat × Nat) (style : Bool) :=
  (lookup key h).map fun e =>
    let p := e.payload.input
    let blocks := (build p (restore e.payload)).blocks
    execute (dynamicService && p.service) style blocks

def linkedLog := (receive [] (request relink) (send east expanded) .complete).2

example :
    let key := (request relink).key
    let after := read legacy current (migrate linkedLog [.duringCopy, .afterSwitch])
    after = some linkedLog ∧
    after.bind (fun h => historicalRun true h key false) = some (direct relink false) ∧
    historicalRun false linkedLog key false ≠ some (direct relink false) := by
  exact ⟨rfl, rfl, by decide⟩

/-- Valid cache rows can answer an input without proving they came from
its keys. The metadata check enforces a stronger admission requirement. -/
example :
    let rows : List (Incremental.Pass.Row Query IR) := [⟨.blue, some (.fixed true), .cold⟩]
    Incremental.Pass.Valid resolve (discover named) rows ∧
      rows.map Incremental.Pass.Row.key ≠ discover named := by
  refine ⟨⟨?_, rfl⟩, by decide⟩
  intro r hr
  cases List.mem_singleton.mp hr
  rfl

end StyleRepair.Publication

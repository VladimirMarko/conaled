import Applications.Durability.Executions

/-! Executable publication at one serialized owner, interpreted by the
accepted-history protocol. Request identity is separate from payload equality. -/
namespace Durability.Publication
open Interaction.Events

variable {P : Type}

def lookup (k : Nat × Nat) : List (Record P) → Option (Record P)
  | [] => none
  | r :: rs => if r.key = k then some r else lookup k rs

theorem lookup_none {e : Record P} {h} (eq : lookup e.key h = none) : Fresh h e := by
  induction h with
  | nil => simp [Fresh]
  | cons a h ih =>
    simp only [lookup] at eq
    split at eq
    · contradiction
    · rename_i ne
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact ne
      · exact ih eq r mem

theorem lookup_some {k : Nat × Nat} {h} {e : Record P} (eq : lookup k h = some e) :
    e ∈ h ∧ e.key = k := by
  induction h with
  | nil => contradiction
  | cons a h ih =>
    simp only [lookup] at eq
    split at eq
    · cases eq; exact ⟨List.mem_cons_self, by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih eq).1, (ih eq).2⟩

theorem lookup_mem {e : Record P} {h : List (Record P)}
    (nd : (h.map Record.key).Nodup) (mem : e ∈ h) : lookup e.key h = some e := by
  induction h with
  | nil => contradiction
  | cons a h ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | hm
    · simp [lookup]
    · have ne : a.key ≠ e.key := fun eq => fresh (List.mem_map.mpr ⟨e, hm, eq.symm⟩)
      simp [lookup, ne, ih tail hm]

/-- A ready machine after any later faults still returns the exact original
acknowledged record, even after unrelated commits. -/
theorem lookup_ack {before after : List (Event P)} {e : Record P} {s h}
    (run : s ∈ targetBehaviors (before ++ .acknowledge e :: after))
    (ready : s.cache = some h) : lookup e.key h = some e :=
  lookup_mem (unique_client _ _ run _ ready) (acknowledged_client before after e _ run _ ready)

/-- Fault schedule for a fresh append. A crash is followed by a completed
recovery. The caller sees no reply at either interruption point. -/
inductive Cut where
  | beforeCommit | beforeAck | complete
  deriving DecidableEq, Repr

inductive Status where
  | interrupted | published | replayed | conflict
  deriving DecidableEq, Repr

structure Result (P : Type) where
  status : Status
  history : List (Record P)
  deriving DecidableEq

def submit [DecidableEq P] (h : List (Record P)) (e : Record P) (cut : Cut) : Result P :=
  match lookup e.key h with
  | some old => ⟨if old = e then .replayed else .conflict, h⟩
  | none =>
    match cut with
    | .beforeCommit => ⟨.interrupted, h⟩
    | .beforeAck => ⟨.interrupted, h ++ [e]⟩
    | .complete => ⟨.published, h ++ [e]⟩

def events (h : List (Record P)) (e : Record P) (cut : Cut) (status : Status) :
    List (Event P) :=
  .invoke e :: match status with
    | .published => [.commit e, .acknowledge e]
    | .replayed => [.acknowledge e]
    | .conflict => [.reject e]
    | .interrupted => match cut with
      | .beforeCommit => [.crash, .recover h]
      | _ => [.commit e, .crash, .recover (h ++ [e])]

def idle (h : List (Record P)) : Abstract P := ⟨h, none, true⟩

theorem submit_spec [DecidableEq P] (h : List (Record P)) (e : Record P) (cut : Cut) :
    Interpret SpecStep (events h e cut (submit h e cut).status)
      (idle h) (idle (submit h e cut).history) := by
  unfold submit
  cases found : lookup e.key h with
  | some old =>
    obtain ⟨mem, key⟩ := lookup_some found
    by_cases eq : old = e
    · subst old
      simp only [ite_true]
      exact ⟨_, .invoke rfl rfl, _, .acknowledge rfl rfl mem, rfl⟩
    · simp only [eq, ite_false]
      exact ⟨_, .invoke rfl rfl, _, .reject rfl rfl mem key eq, rfl⟩
  | none =>
    have fresh := lookup_none (e := e) found
    cases cut with
    | beforeCommit => exact ⟨_, .invoke rfl rfl, _, .crash, _, .recover (a := ⟨h, none, false⟩) rfl, rfl⟩
    | beforeAck =>
      exact ⟨_, .invoke rfl rfl, _, .commit rfl rfl fresh, _, .crash, _, .recover (a := ⟨h ++ [e], none, false⟩) rfl, rfl⟩
    | complete =>
      exact ⟨_, .invoke rfl rfl, _, .commit rfl rfl fresh, _,
        .acknowledge rfl rfl (by simp [idle]), rfl⟩

theorem retry_ack [DecidableEq P] {before after : List (Event P)} {e : Record P} {s h}
    (run : s ∈ targetBehaviors (before ++ .acknowledge e :: after))
    (ready : s.cache = some h) (cut : Cut) :
    submit h e cut = ⟨.replayed, h⟩ := by
  simp [submit, lookup_ack run ready]

/-- A concrete retained-cell witness for publication, a crash during
the first read, completed recovery, and an exact retry without append. -/
def restartEvents (e : Record P) : List (Event P) :=
  [.crash, .internal, .crash, .internal, .internal, .internal,
   .recover [e], .invoke e, .acknowledge e]

def commitEvents (e : Record P) : List (Event P) :=
  [.invoke e, .internal, .internal, .internal, .commit e]

theorem recovered_once (e : Record P) :
    ∃ s ∈ targetBehaviors (commitEvents e ++ .acknowledge e :: restartEvents e),
      s.cache = some [e] := by
  let p := appendPlan (fun _ => none) emptyRoot [] (empty_rep _) 0 e rfl
  let u := prepareState (invokeState initial e) p
  let v := writeState u 0 (.node none e)
  let t := acknowledgeState (publishState (persistState v 0 (.node none e)) p)
  have first : Interpret Step (commitEvents e ++ [.acknowledge e]) initial t :=
    append_execution initial [] rfl rfl rfl (empty_rep _) 0 e rfl
      (by simp [initial]) (by simp [Fresh])
  let down := crashState t
  let start := { down with cursor := some (.tailCells (some 0) [] []) }
  let node := { start with cursor := some (.tailCells none [] [e]) }
  let done := { node with cursor := some (.done [e]) }
  let up := { done with cache := some [e], cursor := none }
  have second : Interpret Step (restartEvents e) t up :=
    ⟨down, .crash, start, .startRead rfl rfl (.log rfl), down, .crash,
     start, .startRead rfl rfl (.log rfl), node, .read rfl rfl (.node rfl),
     done, .read rfl rfl .finish, up, .recover rfl rfl,
     invokeState up e, .invoke rfl rfl rfl, up, .acknowledge rfl rfl rfl List.mem_cons_self, rfl⟩
  refine ⟨up, ?_, rfl⟩
  change Interpret Step ((commitEvents e ++ [.acknowledge e]) ++ restartEvents e) initial up
  rw [interpret_append]
  exact ⟨t, first, second⟩

section Admission
variable {I K V : Type} (keys : I → List K) (f : K → V)

/-- Untrusted ordered rows include the dependency keys, not just values. -/
def produce (x : I) : List (K × V) := (keys x).map fun k => (k, f k)

/-- Only the owner constructs a durable result. Retain the full request
for retries even when two requests project to the same dependencies. -/
structure Receipt where
  input : I
  rows : List (K × V)
  valid : rows = produce keys f input
  deriving DecidableEq

inductive Refusal where
  | metadata | content
  deriving DecidableEq, Repr

def localResult (q : Record I) : Record (Receipt keys f) :=
  ⟨q.session, q.id, q.payload, produce keys f q.payload, rfl⟩

/-- The owner supplies q independently. Validation recomputes the producer
function. A trusted local recovery does not go back through this check. -/
def admitRows [DecidableEq K] [DecidableEq V] (q : Record I) (rows : List (K × V)) :
    Except Refusal (Record (Receipt keys f)) :=
  if rows.map Prod.fst = keys q.payload then
    if h : rows = produce keys f q.payload then
      .ok ⟨q.session, q.id, q.payload, rows, h⟩
    else .error .content
  else .error .metadata

theorem admitted_iff [DecidableEq K] [DecidableEq V] (q : Record I)
    (rows : List (K × V)) (e : Record (Receipt keys f)) :
    admitRows keys f q rows = .ok e ↔
      rows = produce keys f q.payload ∧ e = localResult keys f q := by
  constructor
  · intro eq
    unfold admitRows at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    rename_i h
    subst rows
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [admitRows, produce, List.map_map, Function.comp_def, localResult]

end Admission
end Durability.Publication

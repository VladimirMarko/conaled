import Examples.StyleRemote
import Examples.StyleRetryWork

namespace StyleRepair.Publication.Remote
open Durability Durability.Publication Shared Evolution

abbrev Entry := Record (Program × Option Values)

structure Work where
  metadataBindings : Nat := 0
  identities : Nat := 0
  inputBindings : Nat := 0
  nameProbes : Nat := 0
  valuePairs : Nat := 0
  deriving Repr, DecidableEq

def compareValues : List (Op × IR) → Values → Bool × Nat
  | [], [] => (true, 0)
  | [], _ | _, [] => (false, 0)
  | x :: xs, y :: ys =>
    if x.2 = y then
      let r := compareValues xs ys
      (r.1, r.2 + 1)
    else (false, 1)

theorem compareValues_iff (xs : List (Op × IR)) (ys : Values) :
    (compareValues xs ys).1 ↔ xs.map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareValues]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareValues]
    | cons y ys => by_cases eq : x.2 = y <;> simp [compareValues, eq, ih]

/-- An alternative to a second history search. Carry the outcome of
the first lookup through validation, with no effect on refusal priority. -/
inductive Target where
  | fresh
  | retry (override : Option Values)
  | conflict

def classify (p : Program) : Option Entry → Target × Nat
  | none => (.fresh, 0)
  | some old =>
    let r := Exact.compareInput old.payload.1 p
    (if r.1 then .retry old.payload.2 else .conflict, r.2)

def Target.override : Target → Option Values
  | .retry v => v
  | _ => none

def Target.commit (t : Target) (h : Sparse) (q : Record Program) (c : Cut) :
    Decision × Sparse :=
  match t with
  | .retry _ => (.submitted .replayed, h)
  | .conflict => (.submitted .conflict, h)
  | .fresh =>
    match c with
    | .beforeCommit => (.submitted .interrupted, h)
    | .beforeAck => (.submitted .interrupted, h ++ [History.evaluate deferred q])
    | .complete => (.submitted .published, h ++ [History.evaluate deferred q])

def process (h : Sparse) (q : Record Program) (w : Packet) (c : Cut) :
    (Decision × Sparse) × Work :=
  let keys := metadata q.payload w
  if ¬ keys.1 then ((.refused .metadata, h), { metadataBindings := keys.2 })
  else
    let found := Exact.countedFind q.key h
    let t := classify q.payload found.1
    let v := values q.payload t.1.override
    let cmp := compareValues w.rows v.1
    let cost : Work := ⟨keys.2, found.2, t.2, v.2, cmp.2⟩
    if cmp.1 then (t.1.commit h q c, cost) else ((.refused .content, h), cost)

def deliver (h : Sparse) (q : Record Program) (w : Packet) (c : Cut) :=
  (process h q w c).1

private theorem target_eq (p : Program) (old : Entry) :
    (classify p (some old)).1 =
      if old.payload.1 = p then .retry old.payload.2 else .conflict := by
  simp [classify, Exact.compareInput_iff]

theorem expected_eq (h : Sparse) (q : Record Program) :
    expected q (lookup q.key (h.map decode)) =
      (values q.payload (classify q.payload (lookup q.key h)).1.override).1 := by
  rw [History.lookup_map decode (fun _ => rfl)]
  cases lookup q.key h with
  | none => exact (shared_eq q.payload).symm
  | some old =>
    rw [target_eq]
    simp only [Option.map_some, expected, decode]
    split
    · rename_i eq
      rw [eq]
      exact (values_eq q.payload old.payload.2).symm
    · exact (shared_eq q.payload).symm

theorem commit_eq (h : Sparse) (q : Record Program) (c : Cut) :
    let t := History.send current (h.map decode) q c
    let r := (classify q.payload (lookup q.key h)).1.commit h q c
    (.submitted t.status, t.history) = (r.1, r.2.map decode) := by
  dsimp only
  unfold History.send
  rw [History.lookup_map decode (fun _ => rfl)]
  cases found : lookup q.key h with
  | none =>
    cases c <;> simp [Target.commit, classify, History.evaluate, decode, deferred]
  | some e =>
    have key := (lookup_some found).2
    have same : History.request (decode e) = q ↔ e.payload.1 = q.payload := by
      simp only [Record.key, Prod.mk.injEq] at key
      rcases q with ⟨a,b,p⟩
      simp [History.request, decode, key.1, key.2]
    rw [target_eq]
    simp only [Option.map_some, same]
    split <;> rfl

theorem deliver_eq (h : Sparse) (q : Record Program) (w : Packet) (c : Cut) :
    let r := deliver h q w c
    spec (h.map decode) q w c = (r.1, r.2.map decode) := by
  dsimp only [deliver, process, spec]
  simp only [Shared.metadata_iff, Exact.countedFind_eq, compareValues_iff,
    expected_eq, expanded]
  split_ifs <;> first | rfl | contradiction | exact commit_eq h q c

theorem history (h : Sparse) (xs : List Exact.Attempt) :
    let t := Exact.runAll deliver h xs
    Exact.runAll spec (h.map decode) xs = (t.1, t.2.map decode) := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => simp only [Exact.runAll, deliver_eq, ih]

/-- Start with old admitted receipts, and drop the old resolver. -/
theorem switch (h : Log) (xs : List Exact.Attempt) :
    let t := Exact.runAll deliver (h.map compact) xs
    Exact.runAll spec (h.map extract) xs = (t.1, t.2.map decode) := by
  simpa [List.map_map, Function.comp_def, decode_compact] using history (h.map compact) xs

theorem sparseRead_eq_spec (h : Log) (xs : List Exact.Attempt) (k : Nat × Nat) :
    sparseRead (Exact.runAll deliver (h.map compact) xs).2 k =
      display (Exact.runAll spec (h.map extract) xs).2 k := by
  rw [switch, display]
  simp [History.lookup_map decode (fun _ => rfl), sparseRead, Option.map_map, Function.comp_def]

theorem historical {before after : List (Event Saved)} {q : Record Program} {s h}
    (trace : s ∈ targetBehaviors (before ++ .acknowledge (saved q) :: after))
    (ready : s.cache = some h) (xs : List Exact.Attempt) :
    sparseRead (Exact.runAll deliver (h.map compact) xs).2 q.key =
      some (report q.payload (compile q.payload)) := by
  have found : lookup q.key (h.map extract) = some (History.evaluate original q) := by
    rw [extract_log, History.lookup_evaluate, Receipt.lookup_strip]
    have he : lookup q.key h = some (saved q) := lookup_ack trace ready
    rw [he]
    rfl
  rw [sparseRead_eq_spec, display, stable_history found xs]
  rfl

end StyleRepair.Publication.Remote

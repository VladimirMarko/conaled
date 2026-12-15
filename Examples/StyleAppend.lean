import Examples.StyleCheckpoint

/-! Serialized compiler publication by append, with a new checkpoint
when the selected interpretation changes. -/
namespace StyleRepair.Publication.Suffix
open Durability Durability.Publication Handoff

def entry (phase : Bool) (q : Record Program) : Bank.Cell :=
  if phase then .inr (History.evaluate (fun _ => false) q) else .inl q

def stage (d : Disk) (x : Bank.Command) (t : Owner) :=
  match x with
  | .offer q _ => push d (entry d.phase q)
  | .activate _ => save d.pages t

private theorem offer (s : Owner) (q : Record Program) (w : Shared.Packet) :
    let u := step s (.offer ⟨q,w,.complete⟩)
    Bank.writes u.1 →
    (Bank.image u.2).header = (Bank.image s).header ∧
      (Bank.image u.2).items = (Bank.image s).items ++ [entry (Bank.image s).header q] := by
  cases s with
  | first j =>
    simp only [step,Exact.store,Batch.check]
    split_ifs <;> simp only
    · simp only [submit]
      split
      · split <;> simp [Bank.writes]
      · simp [Bank.image,entry,Receipt.strip]
    · simp [Bank.writes]
    · simp [Bank.writes]
  | last g =>
    simp only [step,Evidence.deliver]
    split_ifs <;> try solve | simp [Bank.writes]
    simp only [History.send]
    split
    · split <;> simp [Bank.writes]
    · simp [Bank.image,entry]

variable {s : Owner} {d : Disk}

theorem Holds.stage (v : Holds d s) (x : Bank.Command) :
    let u := step s (x.action .complete)
    Bank.writes u.1 →
    Holds (pending d (stage d x u.2)) s ∧ Holds (stage d x u.2) u.2 := by
  intro u publish
  cases x with
  | activate => exact v.save _
  | offer q w =>
    have change := offer s q w publish
    exact v.push _ change.1 (by rw [v.1]; exact change.2)

def dispatch (d : Disk) (s : Owner) (x : Bank.Command) (c : Cut) : Reply × Disk :=
  let u := step s (x.action .complete)
  if Bank.writes u.1 then
    let t := stage d x u.2
    match c with
    | .beforeCommit => (Bank.lost x,pending d t)
    | .beforeAck => (Bank.lost x,t)
    | .complete => (u.1,t)
  else (u.1,d)

theorem Holds.dispatch (v : Holds d s) (x : Bank.Command) (c : Cut) :
    let u := dispatch d s x c
    let t := step s (x.action c)
    u.1 = t.1 ∧ Holds u.2 t.2 := by
  simp only [Suffix.dispatch,Bank.plan s x c,Bank.outcome]
  split
  · rename_i pub
    have h := v.stage x pub
    cases c with
    | beforeCommit => exact ⟨rfl,h.1⟩
    | beforeAck | complete => exact ⟨rfl,h.2⟩
  · exact ⟨rfl,v⟩

def issue : Action → Bank.Command × Cut
  | .offer a => (.offer a.request a.packet,a.cut)
  | .activate p c => (.activate p,c)

def send (d : Disk) (a : Action) : Option Reply × Disk :=
  match reload d with
  | none => (none,d)
  | some owner =>
    let u := dispatch d owner (issue a).1 (issue a).2
    (some u.1,u.2)

theorem Holds.next (v : Holds d s) (a : Action) :
    (send d a).1 = some (step s a).1 ∧ Holds (send d a).2 (step s a).2 := by
  have eq : (issue a).1.action (issue a).2 = a := by cases a <;> rfl
  have h := v.dispatch (issue a).1 (issue a).2
  dsimp only at h
  rw [eq] at h
  simp only [send,v.reload_eq]
  exact ⟨congrArg some h.1,h.2⟩

/-- A failed restart stops the sequence before dispatch. -/
def replay (d : Disk) : List Action → Option (List Reply × Disk)
  | [] => some ([],d)
  | a :: as => do
    let u := send d a
    let y ← u.1
    let t ← replay u.2 as
    return (y :: t.1,t.2)

theorem Holds.history (v : Holds d s) (xs : List Action) :
    ∃ u, replay d xs = some ((Handoff.run step s xs).1,u) ∧ Holds u (Handoff.run step s xs).2 := by
  induction xs generalizing d s with
  | nil => exact ⟨_,rfl,v⟩
  | cons a as ih =>
    obtain ⟨eq,w⟩ := v.next a
    obtain ⟨t,hit,endState⟩ := ih w
    exact ⟨t,by simp [replay,eq,hit,Handoff.run],endState⟩

def read (d : Disk) (k : Nat × Nat) := (reload d).map fun u => inspect u k

theorem correct {r : Reference} (v : Holds d s) (rep : Handoff.Represents s r)
    (xs : List Action) :
    let t := Handoff.run spec r xs
    ∃ u, replay d xs = some (t.1,u) ∧ ∀ k, read u k = some (inspectFull t.2 k) := by
  obtain ⟨u,hit,h⟩ := v.history xs
  obtain ⟨eq,last⟩ := rep.history xs
  rw [eq] at hit
  exact ⟨u,hit,fun k => by simp [read,h.reload_eq,last.read_eq]⟩

/-- Maintenance at a quiescent owner, with release after publication. -/
def consolidate (d : Disk) : Disk :=
  match reload d with
  | none => d
  | some u => compact d u

theorem Holds.consolidate (v : Holds d s) : Holds (consolidate d) s := by
  rw [Suffix.consolidate,v.reload_eq]
  exact v.compact s

def allocation (x : Bank.Command) (u : Reply × Owner) :=
  if Bank.writes u.1 then
    match x with
    | .offer .. => 1
    | .activate _ => (Bank.image u.2).items.length + 1
  else 0

theorem dispatch_space (d : Disk) (s : Owner) (x : Bank.Command) (c : Cut) :
    (dispatch d s x c).2.pages.next =
      d.pages.next + allocation x (step s (x.action .complete)) := by
  unfold dispatch allocation
  dsimp only
  split
  · cases x <;> cases c <;>
      simp [pending,Store.pending,stage,push,Store.append,save,Store.checkpoint,
        wrap_length,Nat.add_assoc]
  · rfl

end StyleRepair.Publication.Suffix

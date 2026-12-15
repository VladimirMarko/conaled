import Examples.StyleDirectory

/-! A serialized selector for a journal and its optional retry directory.
Matching addresses are meaningful within one immutable allocation history.
They do not authenticate a directory imported from another history. -/
namespace StyleRepair.Publication.Restart
open Durability Durability.Publication Journal Handoff Suffix

abbrev Stamp := Bool × Option Nat × Option Nat × Nat

def stamp (d : Disk) : Stamp :=
  (d.phase,d.pages.root.checkpoint,d.pages.root.tail,d.pages.count)

structure Image where
  disk : Disk
  saved : Option (Stamp × Catalog)

def select (i : Image) : Option Catalog := do
  let (tag,v) ← i.saved
  if tag = stamp i.disk then some v else none

def install (d : Disk) (v : Catalog) : Image := ⟨d,some (stamp d,v)⟩
def drop (d : Disk) : Image := ⟨d,none⟩

def Valid (i : Image) (s : Owner) :=
  Holds i.disk s ∧ ∀ v, select i = some v → Matches v s

variable {d : Disk} {i : Image} {s : Owner} {v : Catalog}

theorem valid_install (h : Holds d s) (g : Matches v s) : Valid (install d v) s := by
  exact ⟨h,by simpa [select,install] using g⟩

theorem valid_miss (h : Holds i.disk s) (miss : select i = none) : Valid i s :=
  ⟨h,by simp [miss]⟩

theorem Valid.drop (h : Valid i s) : Valid (Restart.drop i.disk) s :=
  valid_miss h.1 rfl

def rebuild (d : Disk) : Image :=
  match reload d with
  | some s => install d (build s)
  | none => drop d

theorem valid_rebuild (h : Holds d s) : Valid (rebuild d) s := by
  rw [rebuild,h.reload_eq]
  exact valid_install h (matches_build s)

def read (i : Image) (k : Key) :=
  match select i with
  | some v => some (inspect (project v k) k)
  | none => Suffix.read i.disk k

theorem Valid.read_eq (h : Valid i s) (k : Key) : read i k = some (inspect s k) := by
  cases e : select i with
  | none => simp [read,e,Suffix.read,h.1.reload_eq]
  | some v => simp [read,e,(h.2 v e).read]

/-- Choose the journal and directory together. On an offer the private
owner may contain just the hit. Only the incoming capture is staged. -/
def publish (period : Nat) (d : Disk) (v : Catalog) (x : Bank.Command) (c : Cut)
    (u : Reply × Owner) : Reply × Disk × Catalog :=
  if Bank.writes u.1 then
    let t := stage d x u.2
    let w := match x with
      | .offer q _ => extend period v q
      | .activate _ => build u.2
    match c with
    | .beforeCommit => (Bank.lost x,pending d t,v)
    | .beforeAck => (Bank.lost x,t,w)
    | .complete => (u.1,t,w)
  else (u.1,d,v)

theorem Matches.publish (h : Matches v s) (period : Nat) (d : Disk) (x : Bank.Command) (c : Cut) :
    let u := Restart.publish period d v x c (step s (x.action .complete))
    (u.1,u.2.1) = Suffix.dispatch d s x c ∧ Matches u.2.2 (step s (x.action c)).2 := by
  simp only [Restart.publish,Suffix.dispatch,Bank.plan s x c,Bank.outcome]
  split
  · rename_i pub
    cases c with
    | beforeCommit => exact ⟨rfl,h⟩
    | beforeAck | complete =>
      refine ⟨rfl,?_⟩
      cases x with
      | activate => exact matches_build _
      | offer q w => exact h.extend period q w pub
  · exact ⟨rfl,h⟩

theorem Matches.narrow (h : Matches v s) (period : Nat) (d : Disk)
    (q : Record Program) (w : Shared.Packet) (c : Cut) :
    let x := Bank.Command.offer q w
    Restart.publish period d v x c (step (project v q.key) (x.action .complete)) =
      Restart.publish period d v x c (step s (x.action .complete)) := by
  have eq (a b : Reply × Owner) (e : a.1 = b.1) :
      Restart.publish period d v (.offer q w) c a =
      Restart.publish period d v (.offer q w) c b := by
    rcases a with ⟨r,t⟩
    rcases b with ⟨r',t'⟩
    change r = r' at e
    subst r'
    unfold Restart.publish
    split <;> cases c <;> rfl
  exact eq _ _ (h.offer q w)

def serve (period : Nat) (d : Disk) (v : Catalog) (x : Bank.Command) (c : Cut)
    (s : Owner) : Option Reply × Image :=
  let u := publish period d v x c (step s (x.action .complete))
  (some u.1,install u.2.1 u.2.2)

def cold (d : Disk) (a : Action) : Option Reply × Image :=
  let u := Suffix.send d a
  (u.1,drop u.2)

def send (period : Nat) (i : Image) (a : Action) : Option Reply × Image :=
  match select i with
  | none => cold i.disk a
  | some v =>
    match (issue a).1 with
    | .offer q w => serve period i.disk v (.offer q w) (issue a).2 (project v q.key)
    | .activate p =>
      match reload i.disk with
      | some s => serve period i.disk v (.activate p) (issue a).2 s
      | none => (none,drop i.disk)

theorem Valid.send_hit (h : Valid i s) (hit : select i = some v) (period : Nat) (a : Action) :
    send period i a = serve period i.disk v (issue a).1 (issue a).2 s := by
  simp only [send,hit]
  cases (issue a).1 with
  | activate p => rw [h.1.reload_eq]
  | offer q w =>
    dsimp only [serve]
    rw [(h.2 v hit).narrow period i.disk q w (issue a).2]

theorem Valid.next (h : Valid i s) (period : Nat) (a : Action) :
    let u := send period i a
    (u.1,u.2.disk) = Suffix.send i.disk a ∧ Valid u.2 (step s a).2 := by
  cases e : select i with
  | none =>
    simp only [send,e,cold,Restart.drop]
    exact ⟨trivial,(h.1.next a).2,by simp [select]⟩
  | some v =>
    have p := (h.2 v e).publish period i.disk (issue a).1 (issue a).2
    have same : (issue a).1.action (issue a).2 = a := by cases a <;> rfl
    dsimp only at p
    rw [same] at p
    simp only [h.send_hit e,serve]
    refine ⟨?_,valid_install ?_ p.2⟩
    · simp only [Suffix.send,h.1.reload_eq,install]
      exact congrArg (fun u : Reply × Disk => (some u.1,u.2)) p.1
    · have j := (h.1.next a).2
      simp only [Suffix.send,h.1.reload_eq,← p.1] at j
      exact j

def runAll (period : Nat) (i : Image) : List Action → List (Option Reply) × Image
  | [] => ([],i)
  | a :: as =>
    let u := send period i a
    let t := runAll period u.2 as
    (u.1 :: t.1,t.2)

theorem Valid.history (h : Valid i s) (period : Nat) (xs : List Action) :
    let u := runAll period i xs
    let t := Handoff.run step s xs
    u.1 = t.1.map some ∧ Valid u.2 t.2 := by
  induction xs generalizing i s with
  | nil => exact ⟨rfl,h⟩
  | cons a as ih =>
    obtain ⟨eq,g⟩ := h.next period a
    obtain ⟨ans,w⟩ := ih g
    exact ⟨congrArg₂ List.cons ((congrArg Prod.fst eq).trans (h.1.next a).1) ans,w⟩

theorem correct {r : Reference} (h : Valid i s) (rep : Handoff.Represents s r)
    (period : Nat) (xs : List Action) :
    let u := runAll period i xs
    let t := Handoff.run spec r xs
    u.1 = t.1.map some ∧ ∀ k, read u.2 k = some (inspectFull t.2 k) := by
  obtain ⟨answers,v⟩ := h.history period xs
  obtain ⟨eq,rel⟩ := rep.history xs
  rw [eq] at answers
  exact ⟨answers,fun k => (v.read_eq k).trans (congrArg some (rel.read_eq k))⟩

end StyleRepair.Publication.Restart

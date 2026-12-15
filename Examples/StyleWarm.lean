import Examples.StyleKeyView

/-! A volatile cache private to the serialized compiler owner.
Loss of the cache always leaves the durable root authoritative. -/
namespace StyleRepair.Publication.Warm
open Durability Durability.Publication Journal Handoff Suffix

structure Session where
  disk : Disk
  cache : Option Cache

def Tracks (s : Owner) : Option Cache → Prop
  | none => True
  | some v => Good v ∧ full v = s

def Valid (d : Session) (s : Owner) := Holds d.disk s ∧ Tracks s d.cache

def start (d : Disk) : Session := ⟨d,none⟩

def ready (m : Mode) (d : Session) : Option Cache :=
  match d.cache with
  | some v => some v
  | none => (reload d.disk).map (load m)

def keep (v : Cache) (x : Bank.Command) (c : Cut) (y : Reply) : Option Cache :=
  match x,c with
  | .offer q _,.complete => some (if Bank.writes y then extend v q else v)
  | _,_ => none

def issueWith (d : Disk) (v : Cache) (x : Bank.Command) (c : Cut) : Option Reply × Session :=
  let u := dispatch d (view v x) x c
  (some u.1,⟨u.2,keep v x c u.1⟩)

def send (m : Mode) (d : Session) (a : Action) : Option Reply × Session :=
  match ready m d with
  | none => (none,d)
  | some v => issueWith d.disk v (issue a).1 (issue a).2

def read (m : Mode) (d : Session) (k : Key) :=
  (ready m d).map fun v => inspect (one v k) k

variable {v : Cache} {d : Session} {s : Owner}

theorem Valid.ready (h : Valid d s) (m : Mode) :
    ∃ v, Warm.ready m d = some v ∧ Good v ∧ full v = s := by
  obtain ⟨hold,cache⟩ := h
  cases e : d.cache with
  | none => exact ⟨_,by simp [Warm.ready,e,hold.reload_eq],load_ok m s⟩
  | some v =>
    rw [e] at cache
    exact ⟨v,by simp [Warm.ready,e],cache⟩

theorem Valid.read_eq (h : Valid d s) (m : Mode) (k : Key) :
    read m d k = some (inspect s k) := by
  obtain ⟨v,hit,g,rfl⟩ := h.ready m
  simp [read,hit,g.read]

private theorem published {q : Record Program} {w : Shared.Packet}
    (pub : Bank.writes (step s (.offer ⟨q,w,.complete⟩)).1) :
    (step s (.offer ⟨q,w,.complete⟩)).1 = .decision (.submitted .published) := by
  have ok (y : Decision) (h : Bank.writes (.decision y)) : y = .submitted .published := by
    cases y with
    | refused | malformed => contradiction
    | submitted a => cases a <;> first | rfl | contradiction
  cases s <;> simp only [step] at pub ⊢ <;> rw [ok _ pub]

theorem Good.keep (h : Good v) (x : Bank.Command) (c : Cut) :
    let u := step (full v) (x.action c)
    Tracks u.2 (keep v x c u.1) := by
  cases x with
  | activate => exact trivial
  | offer q w =>
    cases c with
    | beforeAck | beforeCommit => exact trivial
    | complete =>
      dsimp only [Warm.keep,Tracks,Bank.Command.action]
      split
      · rename_i pub
        exact h.published q w (Warm.published pub)
      · rename_i skip
        refine ⟨h,?_⟩
        have eq := Bank.plan (full v) (.offer q w) .complete
        simp only [Bank.Command.action,Bank.outcome,skip] at eq
        exact (congrArg Prod.snd eq).symm

theorem Valid.next (h : Valid d s) (m : Mode) (a : Action) :
    (send m d a).1 = some (step s a).1 ∧ Valid (send m d a).2 (step s a).2 := by
  obtain ⟨v,hit,g,rfl⟩ := h.ready m
  have same : (issue a).1.action (issue a).2 = a := by cases a <;> rfl
  have disk := h.1.dispatch (issue a).1 (issue a).2
  have mem := g.keep (issue a).1 (issue a).2
  dsimp only at disk mem
  rw [same] at disk mem
  simp only [Warm.send,hit,issueWith,g.dispatch,disk.1]
  exact ⟨trivial,disk.2,mem⟩

theorem Valid.cold (h : Valid d s) (m : Mode) (a : Action) :
    ((send m d a).1,(send m d a).2.disk) = Suffix.send d.disk a := by
  obtain ⟨v,hit,g,rfl⟩ := h.ready m
  simp only [Warm.send,hit,issueWith,g.dispatch,Suffix.send,h.1.reload_eq]

theorem failed (m : Mode) (u : Disk) (miss : reload u = none) (a : Action) :
    send m (start u) a = (none,start u) := by
  simp [send,ready,start,miss]

def runAll (m : Mode) (d : Session) : List Action → List (Option Reply) × Session
  | [] => ([],d)
  | a :: as =>
    let u := send m d a
    let t := runAll m u.2 as
    (u.1 :: t.1,t.2)

theorem Valid.history (h : Valid d s) (m : Mode) (xs : List Action) :
    let u := runAll m d xs
    let t := Handoff.run step s xs
    u.1 = t.1.map some ∧ Valid u.2 t.2 := by
  induction xs generalizing d s with
  | nil => exact ⟨rfl,h⟩
  | cons a as ih =>
    obtain ⟨eq,v⟩ := h.next m a
    obtain ⟨ans,w⟩ := ih v
    exact ⟨congrArg₂ List.cons eq ans,w⟩

theorem correct {r : Reference} (h : Valid d s) (rep : Handoff.Represents s r)
    (m : Mode) (xs : List Action) :
    let u := runAll m d xs
    let t := Handoff.run spec r xs
    u.1 = t.1.map some ∧ ∀ k, read m u.2 k = some (inspectFull t.2 k) := by
  obtain ⟨answers,v⟩ := h.history m xs
  obtain ⟨eq,rel⟩ := rep.history xs
  rw [eq] at answers
  exact ⟨answers, fun k => (v.read_eq m k).trans (congrArg some (rel.read_eq k))⟩

end StyleRepair.Publication.Warm

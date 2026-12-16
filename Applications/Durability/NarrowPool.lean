import Applications.Durability.NarrowOwner
import Mathlib.Data.Fin.Pigeonhole

/-! A restore must choose an owner with no outstanding draft.
Releasing a reservation assumes all copies have been drained. -/
namespace Durability.Narrow

structure Pool (n : Nat) where
  selected : Fin n
  disk : Disk
  held : Vector Bool n
  deriving DecidableEq

namespace Pool
variable {n : Nat}
def root (p : Pool n) : Root := ⟨p.selected.val, p.disk⟩

def hold (p : Pool n) : Option (Ticket × Pool n) := do
  if p.held[p.selected] then none else
    let t ← capture p.root
    return (t,{p with held := p.held.set p.selected true})

def retire (p : Pool n) (i : Fin n) : Pool n :=
  {p with held := p.held.set i false}

def restore (p : Pool n) (d : Disk) : Option (Pool n) :=
  ((List.finRange n).find? fun i => !p.held[i]).map fun i => ⟨i,d,p.held⟩

theorem blocked (p : Pool n) (d : Disk) :
    p.restore d = none ↔ ∀ i : Fin n, p.held[i] = true := by
  simp [restore,List.find?_eq_none]

theorem available (p : Pool n) (d : Disk) (i : Fin n) :
    ∃ q, (p.retire i).restore d = some q := by
  apply Option.ne_none_iff_exists'.mp
  intro a
  have h := (blocked _ _).mp a i
  simp [retire] at h

theorem vacant {p q : Pool n} {d : Disk} (h : p.restore d = some q) :
    q.held = p.held ∧ q.disk = d ∧ p.held[q.selected] = false := by
  obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl,rfl,by simpa using List.find?_some e⟩

theorem hold_iff {p : Pool n} {t : Ticket} :
    (∃ q, p.hold = some (t,q)) ↔ p.held[p.selected] = false ∧ capture p.root = some t := by
  unfold hold
  split
  · simp_all
  cases e : capture p.root <;> simp_all

theorem only_free {p : Pool n} {i : Fin n} (h : ∀ j : Fin n, j ≠ i → p.held[j] = true)
    (d : Disk) : ∃ q, (p.retire i).restore d = some q ∧ q.selected = i := by
  obtain ⟨q,ok⟩ := available p d i
  refine ⟨q,ok,?_⟩
  by_contra ne
  have free := (vacant ok).2.2
  simp [retire,Fin.val_ne_of_ne (Ne.symm ne)] at free
  exact Bool.noConfusion ((h _ ne).symm.trans free)

variable {p q : Pool n} {t : Ticket} {i : Fin n}

theorem held_after (h : p.hold = some (t,q)) :
    capture p.root = some t ∧ q.root = p.root ∧ q.held[p.selected] = true := by
  simp only [hold] at h
  split at h
  · contradiction
  cases e : capture p.root with
  | none => simp [e] at h
  | some a =>
    simp [e] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl,by simp⟩

/-- A presentation can still arrive during this sequence of transitions.
Changes to the selected disk alone cover ordinary commands and publication. -/
inductive Live (i : Fin n) : Pool n → Pool n → Prop
  | refl (p : Pool n) : Live i p p
  | update {p q : Pool n} (h : Live i p q) (d : Disk) : Live i p {q with disk := d}
  | reserve {p q z : Pool n} {t : Ticket} (h : Live i p q) (g : q.hold = some (t,z)) : Live i p z
  | drain {p q : Pool n} (h : Live i p q) (j : Fin n) (ne : j ≠ i) : Live i p (q.retire j)
  | select {p q z : Pool n} {d : Disk} (h : Live i p q) (g : q.restore d = some z) : Live i p z

theorem Live.protected_owner (h : Live i p q) (pin : p.held[i] = true) :
    q.held[i] = true ∧ (p.selected ≠ i → q.selected ≠ i) := by
  induction h with
  | refl => exact ⟨pin,id⟩
  | update _ _ ih => exact ih
  | drain _ j ne ih => exact ⟨by simpa [retire,Vector.getElem_set,Fin.val_ne_of_ne ne] using ih.1,ih.2⟩
  | @reserve q z t _ g ih =>
    unfold hold at g
    split at g
    · contradiction
    cases c : capture q.root with
    | none => simp [c] at g
    | some a =>
      simp [c] at g
      obtain ⟨rfl,rfl⟩ := g
      exact ⟨by simp [Vector.getElem_set]; exact .inr ih.1,ih.2⟩
  | select _ g ih =>
    obtain ⟨e,_,free⟩ := vacant g
    exact ⟨by rw [e]; exact ih.1,fun _ h => by simp [h,ih.1] at free⟩

theorem fenced {a b : Pool n} {d : Disk} (h : p.hold = some (t,q))
    (past : Live p.selected q a) (cut : a.restore d = some b)
    {z : Pool n} (future : Live p.selected b z) (c : Window) :
    publish full t z.root c = (.stale,z.disk) ∧
      publish quick t z.root c = (.stale,z.disk) := by
  obtain ⟨g,_,lock⟩ := held_after h
  have pin := (past.protected_owner lock).1
  obtain ⟨same,_,free⟩ := vacant cut
  have diff : b.selected ≠ p.selected := by
    intro e
    simp [e,pin] at free
  have ne := (future.protected_owner (by rw [same]; exact pin)).2 diff
  have fresh : p.root.owner ≠ z.root.owner := Fin.val_ne_of_ne (Ne.symm ne)
  have later : Later p.root z.root := fun eq => (fresh eq).elim
  have separate : z.root ≠ p.root := fun eq => fresh (congrArg Root.owner eq.symm)
  simp only [publish,full_iff g,quick_iff g later,separate,ite_false]
  exact ⟨rfl,rfl⟩

theorem after_hold {z : Pool n} {s : State}
    (h : p.hold = some (t,q)) (now : recover z.disk = some s)
    (c : Window) (xs : List Cmd) :
    let a := publish full t z.root c
    let u := outcome p.root z.root s c
    let v := replies u.2 xs
    a.1 = u.1 ∧ recover a.2 = some u.2 ∧
    ∃ d, replay a.2 xs = some (v.1,d) ∧ recover d = some v.2 ∧
      ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k := by
  have g := (held_after h).1
  exact continuation g now (full_iff g z.root) c xs

/-- Across identically restored journals, a deterministic presentation
can depend on all current metadata. It still cannot distinguish two
identical tickets arriving at the same selection. -/
theorem exhausted (issued : Fin (n+1) → Fin n) (d : Disk)
    (draft : Fin (n+1) → Ticket)
    (same : ∀ j, capture ⟨(issued j).val,d⟩ = some (draft j))
    (gate : Fin (n+1) → Ticket → Bool)
    (accept : ∀ j, gate j (draft j) = true)
    (reject : ∀ i j, i < j → gate j (draft i) = false) : False := by
  have inj : Function.Injective issued := by
    have no (i j) (lt : i < j) (e : issued i = issued j) : False := by
      have h := same i
      rw [e,same j] at h
      have a := reject i j lt
      rw [← Option.some.inj h,accept] at a
      contradiction
    intro i j e
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|lt
    · exact (no _ _ lt e).elim
    · exact Fin.ext eq
    · exact (no _ _ lt e.symm).elim
  exact Nat.not_succ_le_self n (Fin.le_of_injective issued inj)

end Pool
end Durability.Narrow

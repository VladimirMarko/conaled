import Promises
import Applications.Progress.Streams

set_option autoImplicit false
set_option warningAsError true
namespace Promises
open Progress

variable {S A T : Type}

/-- The clock counts yields, so the observed relation hides elapsed pulls. -/
def Answers (p : Producer S A) (s : S) (n : Nat) (xs : List A) : Prop :=
  xs.length = n ∧ ∃ t k, Delivers p s xs t k

def Exact (c : Coalgebra T A) (a : T) (n : Nat) (xs : List A) : Prop :=
  xs = unfold c a n

theorem productive_iff (p : Producer S A) (s : S) :
    Covered (fun _ => True) (Answers p s) ↔ Productive p s := by
  constructor
  · intro h n
    obtain ⟨xs,len,t,k,e⟩ := h n trivial
    exact ⟨xs,t,k,len,e⟩
  · intro h n _
    obtain ⟨xs,t,k,len,e⟩ := h n
    exact ⟨xs,len,t,k,e⟩

theorem unique {p : Producer S A} {s : S} {n : Nat} {xs ys : List A}
    (x : Answers p s n xs) (y : Answers p s n ys) : xs = ys := by
  obtain ⟨a,_,_,hx⟩ := x
  obtain ⟨b,_,_,hy⟩ := y
  have e := hx.coherent hy
  rwa [show ys.length = xs.length from b.trans a.symm, List.take_length,
    show xs.length = ys.length from a.trans b.symm, List.take_length] at e

theorem exact_iff (p : Producer S A) (s : S) (c : Coalgebra T A) (a : T) :
    (Productive p s ∧ Ensures (fun _ => True) (Answers p s) (Exact c a)) ↔
      ∀ n, Answers p s n (unfold c a n) := by
  constructor
  · rintro ⟨h,e⟩ n
    obtain ⟨xs,hx⟩ := (productive_iff p s).mpr h n trivial
    exact (show xs = _ from e n trivial xs hx) ▸ hx
  · intro h
    exact ⟨(productive_iff p s).mp fun n _ => ⟨_,h n⟩,fun n _ _ hx => unique hx (h n)⟩

theorem both (c : Coalgebra S A) (a : S) :
    (Productive (guarded c) a ∧
      Ensures (fun _ => True) (Answers (guarded c) a) (Exact c a)) ∧
    (Productive (paused c) (false,a) ∧
      Ensures (fun _ => True) (Answers (paused c) (false,a)) (Exact c a)) := by
  rw [exact_iff, exact_iff]
  exact ⟨fun n => ⟨unfold_length ..,_,_,guarded_delivery c a n⟩,
         fun n => ⟨unfold_length ..,_,_,paused_delivery c a n⟩⟩

def mute (c : Coalgebra S A) := filterProducer (fun _ => false) c

theorem starvation (c : Coalgebra S A) (a : S) :
    Ensures (fun _ => True) (Answers (mute c) a) (Exact c a) ∧
    ¬ ∃ xs, Answers (mute c) a 1 xs := by
  have zero {n xs} (h : Answers (mute c) a n xs) : xs = [] := by
    obtain ⟨_,_,_,e⟩ := h
    cases e with
    | nil => rfl
    | cons step _ => exact (silent_no_evaluation (fun s => (c s).2) step).elim
  constructor
  · intro n _ xs h
    have len := h.1
    rw [zero h] at len
    rw [zero h, ← len]
    rfl
  · rintro ⟨xs,h⟩
    have len := h.1
    simp [zero h] at len

end Promises

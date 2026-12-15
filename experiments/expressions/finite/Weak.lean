import Positive

/-! A single Boolean test of negation suffices even when the alphabet is Prop. -/

namespace Cut

def WeakClassifier : Prop :=
  ∃ f : Prop → Bool, ∀ P, f P = true ↔ ¬ P

theorem weak_of_observable (obs : Observable Prop) : WeakClassifier := by
  obtain ⟨g, h⟩ := obs False True (fun e => e.mpr trivial)
  refine ⟨fun P => decide (g P = g False), fun P => ?_⟩
  rw [decide_eq_true_eq]
  exact ⟨fun he hp => h (he.symm.trans (congrArg g (propext (iff_true_intro hp)))),
    fun np => congrArg g (propext (iff_false_intro np))⟩

theorem weak_cases (w : WeakClassifier) (P : Prop) : ¬ P ∨ ¬¬ P := by
  obtain ⟨f, h⟩ := w
  by_cases e : f P = true
  · exact .inl ((h P).mp e)
  · exact .inr (fun n => e ((h P).mpr n))

theorem positive_of_weak (w : WeakClassifier) (X : Type) : Positive X := by
  apply positive_iff.mpr
  constructor
  · obtain ⟨f, h⟩ := w
    intro x y ne
    refine ⟨fun z => f (x = z), fun e => ?_⟩
    exact (h (x = x)).mp (e.trans ((h (x = y)).mpr ne)) rfl
  · intro x y s t ne
    rcases weak_cases w (x = y) with n | nn
    · exact .inl n
    · exact .inr (fun e => nn (fun h => ne (congrArg₂ List.cons h e)))

theorem all_positive : (∀ X : Type, Positive X) ↔ WeakClassifier :=
  ⟨fun h => weak_of_observable (necessary (h Prop)).1, positive_of_weak⟩

theorem stable_iff (pos : Positive X) :
    Complete X ↔ ∀ x y : X, ¬¬(x = y) → x = y := by
  rw [exact_requirement]
  constructor
  · intro sep x y nn
    apply sep
    intro f
    by_cases e : f x = f y
    · exact e
    · exact (nn (fun h => e (congrArg f h))).elim
  · intro stable x y h
    apply stable
    intro ne
    obtain ⟨f, diff⟩ := (necessary pos).1 x y ne
    exact diff (h f)

theorem positive_prop : Positive Prop ↔ WeakClassifier :=
  ⟨fun h => weak_of_observable (necessary h).1, fun w => positive_of_weak w Prop⟩

theorem complete_of_positive (p : Positive Prop) :
    Complete Prop ↔ ∀ P : Prop, ¬¬ P → P := by
  refine ⟨needs_dne, fun dne => (stable_iff p).mpr ?_⟩
  exact fun _ _ => dne _

#print axioms all_positive
#print axioms stable_iff
#print axioms complete_of_positive
end Cut

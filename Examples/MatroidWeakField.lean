import Applications.Matroid.WeakFieldUniqueness
import Examples.MatroidCoefficients

/-! # Local field coordinates on infinite labels and at small ranks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWeakField
open Applications.Matroid Applications.Matroid.FieldPlucker MatroidCoefficients

/-- Two nonzero parallel classes on infinitely many labels in characteristic two. -/
def columns (i : ℕ) : ZMod 2 × ZMod 2 :=
  if i % 2 = 0 then (1,0) else (0,1)

def binary : PluckerCoordinates (ZMod 2) ℕ 2 :=
  rankTwo columns ⟨0,1,by simp [minorTwo,columns]⟩

theorem binary_weak : binary.Weak := (rankTwo_strong _ _).weak

/-- Local data force the value on a disjoint basis as well as a dependent pair. -/
theorem forced_pair (q : PluckerCoordinates (ZMod 2) ℕ 2) (hq : q.Weak)
    (hb : q ![0,1] = 1)
    (h : ∀ i e, binary (Function.update ![0,1] i e) = q (Function.update ![0,1] i e)) :
    q ![2,3] = 1 ∧ q ![0,2] = 0 := by
  have he : binary ![0,1] = 1 := by simp [binary, rankTwo, minorTwo, columns]
  rw [← eq_of_update binary_weak hq (he.symm ▸ one_ne_zero) (he.trans hb.symm) h]
  simp [binary, rankTwo, minorTwo, columns]

theorem rank_zero {k E : Type*} [Field k] (p q : PluckerCoordinates k E 0)
    (hp : p.Weak) (hq : q.Weak) (h : p ![] = q ![]) : p = q := by
  obtain ⟨b,hb⟩ := p.nonzero
  exact eq_of_update hp hq hb (by rwa [Subsingleton.elim b ![]]) (fun i ↦ Fin.elim0 i)

/-- Omitting one replacement can already lose the projective class in rank one. -/
theorem missing_replacement :
    let b : Fin 1 → Fin 2 := ![0]
    lineCoordinates 1 b = lineCoordinates 2 b ∧
    (∀ i e, e ≠ 1 → lineCoordinates 1 (Function.update b i e) =
      lineCoordinates 2 (Function.update b i e)) ∧
    ¬ (lineCoordinates 1).ScalarEquivalent (lineCoordinates 2) := by
  refine ⟨rfl, ?_, line_not_scalarEquivalent⟩
  intro i e h
  fin_cases i
  fin_cases e
  · rfl
  · exact (h rfl).elim

theorem line_normalized (a b : ℚ) :
    (lineCoordinates a).ScalarEquivalent (lineCoordinates b) ↔ a = b := by
  have he (x : ℚ) : lineCoordinates x ![0] ≠ 0 := one_ne_zero
  constructor
  · intro h
    have eq := (scalarEquivalent_iff_update (line_strong a).weak (line_strong b).weak
      (he a) (he b)).mp h 0 1
    change a / 1 = b / 1 at eq
    simpa using eq
  · rintro rfl
    exact PluckerCoordinates.scalarEquivalent_refl _

end Examples.MatroidWeakField

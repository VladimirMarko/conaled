import Applications.Matroid.QuadrangleIntegration
import Applications.Matroid.CocircuitChart
import Examples.MatroidWeakFieldRecovery
import Examples.MatroidStabilizer

/-! # A square-free fundamental graph and independent component scalars -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidQuadrangles
open Set Applications.Matroid Applications.Matroid.Quadrangles
open Applications.Matroid.PluckerCoordinates Applications.Matroid.FieldPlucker
open MatroidCoefficients MatroidWeakFieldRecovery

-- A triangle closes at its starting vertex and needs no shortcut.
open Applications.Graphs.WalkPotential
example {G : Type*} [Group G] : Shortcut (fun _ : Unit ↦ (⊤ : SimpleGraph (Fin 3)))
    (fun _ _ _ ↦ (1 : G)) where
  laws _ := (show Realizes _ _ (fun _ ↦ (1 : G)) from fun _ _ _ ↦ one_mul _).local_laws
  shorten _ _ _ _ _ _ _ _ h k := (k h).elim

abbrev p := sixCoordinates (ZMod 2)
abbrev M := columnMatroid (sixColumns (ZMod 2))
  ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩
abbrev labels : Fin 3 → Fin 6 := ![0,1,2]
abbrev B := range labels

theorem pivot : p labels ≠ 0 := by
  rw [p,sixCoordinates,maximalMinors_apply,labels,sixColumns_minor]
  exact one_ne_zero

theorem base : M.IsBase B := (p.isBase_range labels).mpr pivot

theorem edge (i : Fin 3) (x : Fin 6) (hx : x ∉ B) :
    Step M B (labels i) x ↔ sixColumns (ZMod 2) x i ≠ 0 := by
  have hn : p (Fin.cons (labels i) (labels ∘ i.succAbove)) ≠ 0 := by
    rw [p.cons_delete]
    exact mul_ne_zero (pow_ne_zero _ Coefficients.Tract.epsilon_ne_zero) pivot
  rw [← six_chart,replacementChart_eq_cons,div_ne_zero_iff,and_iff_left hn,
    ← p.isBase_range,Fin.range_cons,range_delete (p.injective_of_ne_zero pivot)]
  exact ⟨fun e ↦ e.base,fun h ↦ ⟨mem_range_self i,hx,h⟩⟩

/-- No pair of distinct basis positions has two common replacements. -/
theorem no_square {a b x y : Fin 6} (e : Step M B a x) (f : Step M B b x)
    (g : Step M B a y) (k : Step M B b y) (hab : a ≠ b) : x = y := by
  obtain ⟨i,rfl⟩ := e.inside
  obtain ⟨j,rfl⟩ := f.inside
  have table : ∀ i j : Fin 3, ∀ x y : Fin 6, i ≠ j →
      sixColumns (ZMod 2) x i ≠ 0 → sixColumns (ZMod 2) x j ≠ 0 →
      sixColumns (ZMod 2) y i ≠ 0 → sixColumns (ZMod 2) y j ≠ 0 → x = y := by decide
  exact table i j x y (fun h ↦ hab (congrArg labels h))
    ((edge i x e.outside).mp e) ((edge j x f.outside).mp f)
    ((edge i y g.outside).mp g) ((edge j y k.outside).mp k)

theorem cycle : Step M B 0 3 ∧ Step M B 1 3 ∧ Step M B 1 5 ∧
    Step M B 2 5 ∧ Step M B 2 4 ∧ Step M B 0 4 := by
  have h (x : Fin 6) (hx : 3 ≤ x) : x ∉ B := by
    rintro ⟨i,rfl⟩
    fin_cases i <;> simp [labels] at hx
  exact ⟨(edge 0 3 (h 3 (by decide))).mpr (by decide),
    (edge 1 3 (h 3 (by decide))).mpr (by decide),
    (edge 1 5 (h 5 (by decide))).mpr (by decide),
    (edge 2 5 (h 5 (by decide))).mpr (by decide),
    (edge 2 4 (h 4 (by decide))).mpr (by decide),
    (edge 0 4 (h 4 (by decide))).mpr (by decide)⟩

example : ¬ (graph M B).Adj 3 2 ∧ (graph M (replace B 1 5)).Adj 3 2 := by
  obtain ⟨_,e,m,f,_,_⟩ := cycle
  have h : ¬ (graph M B).Adj 3 2 := by
    rintro (k | k)
    · exact e.outside k.inside
    exact ((edge 2 3 e.outside).mp k) rfl
  exact ⟨h,(e.shortcut m f h).1.edge.symm⟩

/-- Change the sign at one neighbour of B. There are no initial squares
to detect this, but the product around the six-cycle obstructs integration. -/
def twist (S : Set (Fin 6)) : ℚˣ := by
  classical
  exact if 3 ∈ S ∧ 1 ∈ S then -1 else 1

theorem obstructed : ¬ Balanced M twist := by
  intro h
  obtain ⟨t,ht⟩ := h.shortcuts.exists_potential ⟨B,base⟩
  have w {a x} (e : Step M B a x) : t a * (twist (replace B a x) / twist B) = t x := by
    rw [← e.forward]
    exact ht e.edge
  obtain ⟨e,f,g,j,k,l⟩ := cycle
  have he := w e
  have hf := w f
  have hg := w g
  have hj := w j
  have hk := w k
  have hl := w l
  simp [twist,B,labels] at he hf hg hj hk hl
  have hn := congrArg (fun u : ℚˣ ↦ (u : ℚ)) (show -t 0 = t 0 by grind only)
  rw [Units.val_neg] at hn
  exact (t 0).ne_zero (by linarith)

open MatroidStabilizer

/-- With only two bases there are no quadrangles. -/
theorem mixed_integrates {G : Type*} [CommGroup G] (q : Set (Fin 4) → G) :
    ∃ (k : G) (t : Fin 4 → G), ∀ S, mixed.native.IsBase S → q S = k * labelProduct t S := by
  apply integrate.mp
  intro S a b x y hS e f g
  have he : replace S a x ≠ S := fun h ↦ e.outside (h ▸ (show x ∈ replace S a x by simp))
  have hf : replace S b y ≠ S := fun h ↦ f.outside (h ▸ (show y ∈ replace S b y by simp))
  have h₁ := (mixed_bases _).mp hS
  have h₂ := (mixed_bases _).mp e.base
  have h₃ := (mixed_bases _).mp f.base
  have h : replace S a x = replace S b y := by grind only
  exact (g.outside (by rw [h]; simp)).elim

/-- Label 0 is a loop and 3 a coloop. Neither participates in the
constraint on the two weights for the parallel pair. -/
example {q : Set (Fin 4) → ℚˣ} {k : ℚˣ} {t : Fin 4 → ℚˣ}
    (h : ∀ S, mixed.native.IsBase S → q S = k * labelProduct t S) (u : Fin 4 → ℚˣ) :
    (∃ l, ∀ S, mixed.native.IsBase S → q S = l * labelProduct u S) ↔
      t 1 / u 1 = t 2 / u 2 := by
  rw [ambiguity h,← StrongCoefficientMatroid.smul_eq_iff,mixed_stabilizer]

end Examples.MatroidQuadrangles

import Applications.Matroid.FourPoint
import Applications.Matroid.FieldRepresentation

/-! # Labelled uniform four-point orbits over a field -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Applications.Matroid.FourPoint
open Coefficients FieldPlucker

variable {K : Type*} [Field K]

/-- Signed rank-two equation, including characteristic two. -/
theorem plucker {p : PluckerCoordinates K (Fin 4) 2} (hp : p.Weak) :
    p ![0,3] * p ![1,2] + p ![0,1] * p ![2,3] = p ![0,2] * p ![1,3] := by
  have hs : (Set.range ![(0 : Fin 4),1,2] \ Set.range ![3]).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  have h := hp.2 _ _ hs
  change (∑ i, p.relationTerms ![0,1,2] ![3] i) = 0 at h
  rw [Fin.sum_univ_three] at h
  simp only [PluckerCoordinates.relationTerms, field_epsilon] at h
  rw [show ![(0 : Fin 4),1,2] ∘ (0 : Fin 3).succAbove = ![1,2] by decide,
    show ![(0 : Fin 4),1,2] ∘ (1 : Fin 3).succAbove = ![0,2] by decide,
    show ![(0 : Fin 4),1,2] ∘ (2 : Fin 3).succAbove = ![0,1] by decide] at h
  change (-1 : K)^1 * p ![1,2] * p ![0,3] + (-1)^2 * p ![0,2] * p ![1,3] +
    (-1)^3 * p ![0,1] * p ![2,3] = 0 at h
  linear_combination -h

/-- Parameters of labelled four-point configurations. -/
abbrev Parameter (K : Type*) [Field K] := {x : K // x ≠ 0 ∧ x ≠ 1}

def columns (x : K) : Fin 4 → K × K := ![(1,0),(0,1),(1,1),(1,x)]

def coordinates (x : K) : PluckerCoordinates K (Fin 4) 2 :=
  rankTwo (columns x) ⟨0,1,by simp [minorTwo, columns]⟩

theorem strong (x : K) : (coordinates x).Strong := rankTwo_strong _ _

theorem full (x : Parameter K) : Full (coordinates x.val) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [coordinates, rankTwo, minorTwo, columns, x.property.1, x.property.2,
      sub_ne_zero, Ne.symm x.property.2]

theorem ratio_coordinates (x : K) : (coordinates x).crossRatio 0 1 2 3 = some x := by
  simp [coordinates, rankTwo, minorTwo, columns, PluckerCoordinates.crossRatio,
    PluckerCoordinates.ratio]

theorem ratios {P : WeakCoefficientMatroid K (Fin 4) 2} (h : Uniform P.native) :
    ∃ x : Parameter K, P.crossRatio 0 1 2 3 = some x.val ∧
      P.crossRatio 0 3 2 1 = some (1 - x.val) := by
  induction P using Quotient.inductionOn with
  | _ p =>
    have hp := (uniform_iff_full p.property).mp h
    have ha := mul_ne_zero (hp 0 3 (by decide)) (hp 1 2 (by decide))
    have hb := mul_ne_zero (hp 0 1 (by decide)) (hp 2 3 (by decide))
    have hd := mul_ne_zero (hp 0 2 (by decide)) (hp 1 3 (by decide))
    have he := plucker p.property
    let x := p.val ![0,3] * p.val ![1,2] / (p.val ![0,2] * p.val ![1,3])
    have hx : x ≠ 1 := by
      intro hx
      have eq := (div_eq_one_iff_eq hd).mp hx
      rw [eq] at he
      exact hb (add_left_cancel (he.trans (add_zero _).symm))
    refine ⟨⟨x, div_ne_zero ha hd, hx⟩, ?_, ?_⟩
    · change p.val.crossRatio 0 1 2 3 = some x
      simp only [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, ite_eq_right hd, x]
    · change p.val.crossRatio 0 3 2 1 = some (1 - x)
      rw [second]
      simp only [PluckerCoordinates.ratio, ite_eq_right hd, Option.some.injEq]
      unfold x
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, he, div_self hd]

theorem weak_field_iff {P Q : WeakCoefficientMatroid K (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Kˣ, t • P = Q) ↔ P.crossRatio 0 1 2 3 = Q.crossRatio 0 1 2 3 := by
  obtain ⟨x, hx, hx'⟩ := ratios hP
  obtain ⟨y, hy, hy'⟩ := ratios hQ
  rw [weak_iff hP hQ, hx, hy, hx', hy', and_iff_left_iff_imp]
  intro h
  rw [Option.some.inj h]

theorem strong_field_iff {P Q : StrongCoefficientMatroid K (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Kˣ, t • P = Q) ↔ P.crossRatio 0 1 2 3 = Q.crossRatio 0 1 2 3 := by
  have hp : Uniform P.toWeak.native := by rwa [StrongCoefficientMatroid.native_toWeak]
  have hq : Uniform Q.toWeak.native := by rwa [StrongCoefficientMatroid.native_toWeak]
  rw [strong_iff hP hQ]
  exact (weak_iff hp hq).symm.trans (weak_field_iff hp hq)

def representative (x : Parameter K) :
    {P : StrongCoefficientMatroid K (Fin 4) 2 // Uniform P.native} :=
  ⟨StrongCoefficientMatroid.mk (coordinates x.val) (strong x.val),
    (uniform_iff_full (strong x.val).weak).mpr (full x)⟩

private theorem exists_parameter (P : WeakCoefficientMatroid K (Fin 4) 2) (h : Uniform P.native) :
    ∃ x : Parameter K, P.crossRatio 0 1 2 3 = some x.val := by
  obtain ⟨x, hx, _⟩ := ratios h
  exact ⟨x, hx⟩

def weakEquiv : WeakOrbits K ≃ Parameter K :=
  classify (fun x : Parameter K ↦ some x.val) (fun _ _ h ↦ Subtype.ext (Option.some.inj h))
    WeakCoefficientMatroid.native (fun P ↦ P.crossRatio 0 1 2 3) exists_parameter
    (fun _ _ ↦ weak_field_iff) (fun x ↦ ⟨(representative x).val.toWeak, by
      rw [StrongCoefficientMatroid.native_toWeak]
      exact (representative x).property⟩) (fun x ↦ ratio_coordinates x.val)

def strongEquiv : StrongOrbits K ≃ Parameter K :=
  classify (fun x : Parameter K ↦ some x.val) (fun _ _ h ↦ Subtype.ext (Option.some.inj h))
    StrongCoefficientMatroid.native (fun P ↦ P.crossRatio 0 1 2 3)
    (fun P h ↦ exists_parameter P.toWeak (by rwa [StrongCoefficientMatroid.native_toWeak]))
    (fun _ _ ↦ strong_field_iff) representative (fun x ↦ ratio_coordinates x.val)

theorem weakEquiv_apply {P : WeakCoefficientMatroid K (Fin 4) 2} (h : Uniform P.native) :
    P.crossRatio 0 1 2 3 = some (weakEquiv (weakOrbit h)).val :=
  (exists_parameter P h).choose_spec

theorem strongEquiv_apply {P : StrongCoefficientMatroid K (Fin 4) 2} (h : Uniform P.native) :
    P.crossRatio 0 1 2 3 = some (strongEquiv (strongOrbit h)).val :=
  (exists_parameter P.toWeak (by rwa [StrongCoefficientMatroid.native_toWeak])).choose_spec

theorem strongEquiv_symm (x : Parameter K) :
    strongEquiv.symm x = strongOrbit (representative x).property := rfl

theorem weakEquiv_symm (x : Parameter K) :
    weakEquiv.symm x = weakOrbit (P := (representative x).val.toWeak)
      (by rw [StrongCoefficientMatroid.native_toWeak]; exact (representative x).property) := rfl

variable {L : Type*} [Field L]

theorem strongEquiv_map (f : Hom K L) {P : StrongCoefficientMatroid K (Fin 4) 2}
    (h : Uniform P.native) :
    (strongEquiv (strongOrbit (P := StrongCoefficientMatroid.map f P)
      (by rwa [StrongCoefficientMatroid.native_map]))).val = f (strongEquiv (strongOrbit h)).val := by
  apply Option.some.inj
  rw [← strongEquiv_apply, StrongCoefficientMatroid.crossRatio_map, strongEquiv_apply h]
  rfl

theorem weakEquiv_map (f : Hom K L) {P : WeakCoefficientMatroid K (Fin 4) 2}
    (h : Uniform P.native) :
    (weakEquiv (weakOrbit (P := WeakCoefficientMatroid.map f P)
      (by rwa [WeakCoefficientMatroid.native_map]))).val = f (weakEquiv (weakOrbit h)).val := by
  apply Option.some.inj
  rw [← weakEquiv_apply, WeakCoefficientMatroid.crossRatio_map, weakEquiv_apply h]
  rfl

end Applications.Matroid.FourPoint

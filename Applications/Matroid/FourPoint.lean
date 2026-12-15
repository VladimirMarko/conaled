import Applications.Matroid.CrossRatio
import Applications.Matroid.RescalingStabilizer
import Mathlib.Tactic.FinCases

/-! # Labelled four-point rescaling over a tract

The matching products [03][12], [02][13] and [01][23] determine two
ratios. Matching four edges including a triangle requires no square roots.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Applications.Matroid
open Coefficients
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

namespace FourPoint

/-- Every pair of distinct labels is a basis. -/
def Uniform (M : _root_.Matroid (Fin 4)) : Prop :=
  ∀ i j : Fin 4, i ≠ j → M.IsBase (Set.range ![i,j])

variable {p q : PluckerCoordinates F (Fin 4) 2}

/-- Nonvanishing of all six unordered minors, in both orientations. -/
def Full (p : PluckerCoordinates F (Fin 4) 2) : Prop :=
  ∀ i j, i ≠ j → p ![i,j] ≠ 0

theorem uniform_iff_full (hp : p.Weak) : Uniform (p.native hp) ↔ Full p := by
  simp only [Uniform, Full, PluckerCoordinates.native_isBase, PluckerCoordinates.isBase_range]

theorem reverse {E : Type*} (r : PluckerCoordinates F E 2) (i j : E) :
    r ![j,i] = Tract.epsilon * r ![i,j] := by
  have he : ![j,i] = ![i,j] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext k
    fin_cases k <;> simp
  rw [he]
  exact r.swap _ _ _ (by decide)

/-- Reversing two pairs cancels the common tract sign. -/
theorem second (p : PluckerCoordinates F (Fin 4) 2) :
    p.crossRatio 0 3 2 1 = PluckerCoordinates.ratio (p ![0,1] * p ![2,3]) (p ![0,2] * p ![1,3]) := by
  unfold PluckerCoordinates.crossRatio
  rw [reverse p 2 3, reverse p 1 3, mul_left_comm, mul_left_comm (p ![0,2])]
  exact PluckerCoordinates.ratio_mul (Units.mk0 _ Tract.epsilon_ne_zero) _ _

theorem ext (h01 : p ![0,1] = q ![0,1]) (h02 : p ![0,2] = q ![0,2])
    (h03 : p ![0,3] = q ![0,3]) (h12 : p ![1,2] = q ![1,2])
    (h13 : p ![1,3] = q ![1,3]) (h23 : p ![2,3] = q ![2,3]) : p = q := by
  have h {i j : Fin 4} (hij : i < j) : p ![i,j] = q ![i,j] := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact h01
      | exact h02
      | exact h03
      | exact h12
      | exact h13
      | exact h23
      | exfalso; revert hij; decide
  apply PluckerCoordinates.ext
  intro x
  have he : x = ![x 0,x 1] := by funext k; fin_cases k <;> rfl
  rcases lt_trichotomy (x 0) (x 1) with hl | heq | hg
  · rw [he]; exact h hl
  · rw [p.repeated x 0 1 (by decide) heq, q.repeated x 0 1 (by decide) heq]
  · rw [he, reverse p, reverse q, h hg]

private theorem complete (hp : Full p) (hq : Full q)
    (h01 : p ![0,1] = q ![0,1]) (h02 : p ![0,2] = q ![0,2])
    (h03 : p ![0,3] = q ![0,3]) (h12 : p ![1,2] = q ![1,2])
    (h : p.crossRatio 0 1 2 3 = q.crossRatio 0 1 2 3)
    (k : p.crossRatio 0 3 2 1 = q.crossRatio 0 3 2 1) : p = q := by
  have a := mul_ne_zero (hp 0 2 (by decide)) (hp 1 3 (by decide))
  have b := mul_ne_zero (hq 0 2 (by decide)) (hq 1 3 (by decide))
  rw [second, second] at k
  simp only [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, ite_eq_right a, ite_eq_right b,
    Option.some.injEq, div_eq_div_iff a b] at h k
  rw [h03, h12, h02] at h
  have h13 := (mul_left_cancel₀ (hq 0 2 (by decide)) (mul_left_cancel₀
    (mul_ne_zero (hq 0 3 (by decide)) (hq 1 2 (by decide))) h)).symm
  rw [h01, h02, h13] at k
  exact ext h01 h02 h03 h12 h13 (mul_left_cancel₀ (hq 0 1 (by decide)) (mul_right_cancel₀ b k))

variable (hp : Full p) (hq : Full q)

/-- Required factor on the edge from i to j, before the common scalar. -/
def factor (hp : Full p) (hq : Full q) (i j : Fin 4) (hij : i ≠ j) : Fˣ :=
  Units.mk0 (q ![i,j]) (hq i j hij) / Units.mk0 (p ![i,j]) (hp i j hij)

/-- The triangle 012 determines the scalar when the weight at 0 is one. -/
def scalar (hp : Full p) (hq : Full q) : Fˣ :=
  factor hp hq 1 2 (by decide) /
    (factor hp hq 0 1 (by decide) * factor hp hq 0 2 (by decide))

def weights (hp : Full p) (hq : Full q) : Fin 4 → Fˣ :=
  ![1, scalar hp hq * factor hp hq 0 1 (by decide),
    scalar hp hq * factor hp hq 0 2 (by decide), scalar hp hq * factor hp hq 0 3 (by decide)]

private theorem match_edge (i j : Fin 4) (hij : i ≠ j)
    (he : weights hp hq i * weights hp hq j = scalar hp hq * factor hp hq i j hij) :
    p.rescale (weights hp hq) ![i,j] = q.scale (scalar hp hq) ![i,j] := by
  rw [PluckerCoordinates.rescale_apply, Fin.prod_univ_two, PluckerCoordinates.scale_apply]
  change ((weights hp hq i * weights hp hq j : Fˣ) : F) * _ = _
  rw [he, Units.val_mul, mul_assoc]
  exact congrArg ((scalar hp hq : F) * ·) (congrArg Units.val
    (div_mul_cancel (Units.mk0 _ (hq i j hij)) (Units.mk0 _ (hp i j hij))))

theorem align (h : p.crossRatio 0 1 2 3 = q.crossRatio 0 1 2 3)
    (k : p.crossRatio 0 3 2 1 = q.crossRatio 0 3 2 1) :
    p.rescale (weights hp hq) = q.scale (scalar hp hq) := by
  apply complete
  · intro i j hij
    rw [PluckerCoordinates.rescale_apply]
    exact mul_ne_zero (Units.ne_zero _) (hp i j hij)
  · intro i j hij
    exact mul_ne_zero (scalar hp hq).ne_zero (hq i j hij)
  · exact match_edge hp hq 0 1 (by decide) (by simp [weights])
  · exact match_edge hp hq 0 2 (by decide) (by simp [weights])
  · exact match_edge hp hq 0 3 (by decide) (by simp [weights])
  · apply match_edge hp hq 1 2 (by decide)
    change (scalar hp hq * factor hp hq 0 1 _) * (scalar hp hq * factor hp hq 0 2 _) = _
    rw [mul_mul_mul_comm, mul_assoc]
    exact congrArg (scalar hp hq * ·) (div_mul_cancel _ _)
  · rwa [PluckerCoordinates.crossRatio_rescale, PluckerCoordinates.crossRatio_scale]
  · rwa [PluckerCoordinates.crossRatio_rescale, PluckerCoordinates.crossRatio_scale]

theorem weak_iff {P Q : WeakCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Fˣ, t • P = Q) ↔
      P.crossRatio 0 1 2 3 = Q.crossRatio 0 1 2 3 ∧
      P.crossRatio 0 3 2 1 = Q.crossRatio 0 3 2 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  induction P using Quotient.inductionOn with
  | _ p =>
    induction Q using Quotient.inductionOn with
    | _ q =>
      have hp := (uniform_iff_full p.property).mp hP
      have hq := (uniform_iff_full q.property).mp hQ
      rintro ⟨h,k⟩
      refine ⟨weights hp hq, ?_⟩
      change _ • WeakCoefficientMatroid.mk p.val p.property =
        WeakCoefficientMatroid.mk q.val q.property
      rw [WeakCoefficientMatroid.smul_mk, WeakCoefficientMatroid.mk_eq_mk]
      exact ⟨scalar hp hq, align hp hq h k⟩

theorem strong_iff {P Q : StrongCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Fˣ, t • P = Q) ↔
      P.crossRatio 0 1 2 3 = Q.crossRatio 0 1 2 3 ∧
      P.crossRatio 0 3 2 1 = Q.crossRatio 0 3 2 1 := by
  have hp : Uniform P.toWeak.native := by rwa [StrongCoefficientMatroid.native_toWeak]
  have hq : Uniform Q.toWeak.native := by rwa [StrongCoefficientMatroid.native_toWeak]
  refine Iff.trans (exists_congr (fun t ↦ ?_)) (weak_iff hp hq)
  rw [← StrongCoefficientMatroid.toWeak_injective.eq_iff, StrongCoefficientMatroid.toWeak_smul]

theorem diagonal {M : _root_.Matroid (Fin 4)} (h : Uniform M) {A : Type*} (t : Fin 4 → A) :
    ConstantOnExchanges M t ↔ ∀ i j, t i = t j := by
  refine ⟨fun he i j ↦ ?_, fun he i j _ ↦ he i j⟩
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨k, hik, hjk⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have hb (a : Fin 4) (ha : a ≠ k) : M.IsBase {a,k} := by
    have eq : Set.range ![a,k] = {a,k} := by
      ext x
      simp [eq_comm, or_comm]
    rw [← eq]
    exact h a k ha
  apply he
  refine ⟨{i,k}, hb i hik, by simp, by simp [Ne.symm hij, hjk], ?_⟩
  have hs : ({i,k} : Set (Fin 4)) \ {i} = {k} := by ext x; simp; grind
  rw [hs]
  exact hb j hjk

theorem weak_stabilizer {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) (t : Fin 4 → Fˣ) :
    t • P = P ↔ ∀ i j, t i = t j :=
  (P.smul_eq_iff t).trans (diagonal h t)

theorem strong_stabilizer {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) (t : Fin 4 → Fˣ) :
    t • P = P ↔ ∀ i j, t i = t j :=
  (P.smul_eq_iff t).trans (diagonal h t)

/-- Two solutions for the same target differ by a single common unit. -/
theorem weak_ambiguity {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) (t s : Fin 4 → Fˣ) :
    t • P = s • P ↔ ∃ u : Fˣ, ∀ i, t i = s i * u := by
  rw [← inv_smul_eq_iff, ← mul_smul, weak_stabilizer h]
  conv_rhs => simp only [← inv_mul_eq_iff_eq_mul]
  exact ⟨fun he ↦ ⟨_, fun i ↦ he i 0⟩, fun ⟨_, hu⟩ i j ↦ (hu i).trans (hu j).symm⟩

theorem strong_ambiguity {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) (t s : Fin 4 → Fˣ) :
    t • P = s • P ↔ ∃ u : Fˣ, ∀ i, t i = s i * u := by
  rw [← StrongCoefficientMatroid.toWeak_injective.eq_iff, StrongCoefficientMatroid.toWeak_smul,
    StrongCoefficientMatroid.toWeak_smul]
  exact weak_ambiguity (by rwa [StrongCoefficientMatroid.native_toWeak]) t s

/-- A change of coefficients may identify orbits. The two mapped ratios
detect exactly when this happens. -/
theorem weak_map_iff (f : Hom F G) {P Q : WeakCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Gˣ, t • WeakCoefficientMatroid.map f P = WeakCoefficientMatroid.map f Q) ↔
      (P.crossRatio 0 1 2 3).map f = (Q.crossRatio 0 1 2 3).map f ∧
      (P.crossRatio 0 3 2 1).map f = (Q.crossRatio 0 3 2 1).map f := by
  have hp : Uniform (WeakCoefficientMatroid.map f P).native := by
    rwa [WeakCoefficientMatroid.native_map]
  have hq : Uniform (WeakCoefficientMatroid.map f Q).native := by
    rwa [WeakCoefficientMatroid.native_map]
  rw [weak_iff hp hq]
  simp only [WeakCoefficientMatroid.crossRatio_map]

theorem strong_map_iff (f : Hom F G) {P Q : StrongCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ t : Fin 4 → Gˣ, t • StrongCoefficientMatroid.map f P = StrongCoefficientMatroid.map f Q) ↔
      (P.crossRatio 0 1 2 3).map f = (Q.crossRatio 0 1 2 3).map f ∧
      (P.crossRatio 0 3 2 1).map f = (Q.crossRatio 0 3 2 1).map f := by
  have hp : Uniform (StrongCoefficientMatroid.map f P).native := by
    rwa [StrongCoefficientMatroid.native_map]
  have hq : Uniform (StrongCoefficientMatroid.map f Q).native := by
    rwa [StrongCoefficientMatroid.native_map]
  rw [strong_iff hp hq]
  simp only [StrongCoefficientMatroid.crossRatio_map]

/-- Restrict the ambient orbit relation to the uniform objects. -/
abbrev Orbits (K : Type*) [Monoid K] {X : Type*} [MulAction (Fin 4 → Kˣ) X]
    (native : X → _root_.Matroid (Fin 4)) :=
  Quotient (Setoid.comap (Subtype.val : {P // Uniform (native P)} → X)
    (MulAction.orbitRel (Fin 4 → Kˣ) X))

/-- A complete observation with a realizing section classifies the restricted orbits. -/
def classify {K : Type*} [Monoid K] {A B : Type*} (observe : B → A)
    (inj : Function.Injective observe) {X : Type*} [MulAction (Fin 4 → Kˣ) X]
    (native : X → _root_.Matroid (Fin 4)) (read : X → A)
    (valid : ∀ P, Uniform (native P) → ∃ x : B, read P = observe x)
    (complete : ∀ P Q, Uniform (native P) → Uniform (native Q) →
      ((∃ t : Fin 4 → Kˣ, t • P = Q) ↔ read P = read Q))
    (rep : B → {P // Uniform (native P)})
    (recover : ∀ x, read (rep x).val = observe x) :
    Orbits K native ≃ B where
  toFun := Quotient.lift (fun p ↦ (valid p.val p.property).choose) (by
    intro p q h
    change (MulAction.orbitRel (Fin 4 → Kˣ) X) p.val q.val at h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      complete _ _ q.property p.property] at h
    exact inj
      ((valid p.val p.property).choose_spec.symm.trans
        (h.symm.trans (valid q.val q.property).choose_spec)))
  invFun x := Quotient.mk _ (rep x)
  left_inv z := by
    induction z using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change (MulAction.orbitRel (Fin 4 → Kˣ) X) (rep (valid _ p.property).choose).val p.val
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
        complete _ _ p.property (rep _).property, recover]
      exact (valid p.val p.property).choose_spec
  right_inv x := inj
    ((valid _ (rep x).property).choose_spec.symm.trans (recover x))

abbrev WeakOrbits (K : Type*) [CommGroupWithZero K] [NullRelation K] [Tract K] :=
  Orbits K (WeakCoefficientMatroid.native (F := K) (E := Fin 4) (r := 2))
abbrev StrongOrbits (K : Type*) [CommGroupWithZero K] [NullRelation K] [Tract K] :=
  Orbits K (StrongCoefficientMatroid.native (F := K) (E := Fin 4) (r := 2))

variable {K : Type*} [CommGroupWithZero K] [NullRelation K] [Tract K]

def weakOrbit {P : WeakCoefficientMatroid K (Fin 4) 2} (h : Uniform P.native) : WeakOrbits K :=
  Quotient.mk _ ⟨P, h⟩

def strongOrbit {P : StrongCoefficientMatroid K (Fin 4) 2} (h : Uniform P.native) : StrongOrbits K :=
  Quotient.mk _ ⟨P, h⟩

end FourPoint
end Applications.Matroid

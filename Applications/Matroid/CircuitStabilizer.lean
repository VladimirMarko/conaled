import Applications.Matroid.ModularTransport

/-! # Stabilizers read directly from circuit supports -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Function Set Coefficients
variable {E F G D : Type*} [CommGroupWithZero F] {X : Set (E → F)}

/-- Saturation and minimality suffice, even before imposing elimination. -/
theorem CircuitFamily.diagonal_eq_iff (h : CircuitFamily X) (t : E → Fˣ) :
    diagonal t '' X = X ↔ ∀ x ∈ X, ∀ i ∈ support x, ∀ j ∈ support x, t i = t j := by
  constructor
  · intro he x hx i hi j hj
    have hd : diagonal t x ∈ X := he.subset (mem_image_of_mem _ hx)
    obtain ⟨a,ha⟩ := h.minimal _ hd _ hx (diagonal_support t x).subset
    have hu (k) (hk : k ∈ support x) : t k = a :=
      Units.ext (mul_right_cancel₀ hk (congrFun ha k))
    exact (hu i hi).trans (hu j hj).symm
  intro ht
  have he (x) (hx : x ∈ X) : ∃ a : Fˣ, diagonal t x = fun i => a.val * x i := by
    obtain ⟨i,hi⟩ := h.nonzero x hx
    refine ⟨t i,?_⟩
    funext j
    by_cases hj : j ∈ support x
    · rw [diagonal,ht x hx j hj i hi]
    simp [diagonal,notMem_support.mp hj]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := he y hy
    rw [ha]
    exact h.scale _ hy _
  intro hx
  obtain ⟨a,ha⟩ := he x hx
  refine ⟨_,h.scale _ hx a⁻¹,?_⟩
  funext i
  change (t i).val * (a⁻¹.val * x i) = _
  rw [mul_left_comm,show (t i).val * x i = a.val * x i from congrFun ha i]
  simp

namespace ModularCircuits
variable [NullRelation F] [Tract F] [Fintype E] {r : ℕ}
  (S : ModularCircuits F E r) (t : E → Fˣ)

instance : MulAction (E → Fˣ) (ModularCircuits F E r) where
  smul := rescale
  one_smul := rescale_one
  mul_smul t u S := S.rescale_mul t u

theorem smul_eq_iff : t • S = S ↔ ConstantOnExchanges S.toWeak.matroid t := by
  obtain ⟨P,rfl⟩ := projective.surjective S
  change (projective P).rescale t = projective P ↔ _
  rw [rescale_projective,projective.injective.eq_iff,native,P.smul_eq_iff]

theorem fixed_iff : t • S = S ↔ diagonal t⁻¹ '' S.circuits = S.circuits := by
  rw [← circuits_rescale]
  exact ⟨fun h => congrArg circuits h,fun h => ModularCircuits.ext h⟩

theorem constant_iff : ConstantOnExchanges S.toWeak.matroid t ↔
    ∀ x ∈ S.circuits, ∀ i ∈ support x, ∀ j ∈ support x, t i = t j := by
  rw [← S.smul_eq_iff,S.fixed_iff,S.family.diagonal_eq_iff]
  simp only [Pi.inv_apply,inv_inj]

def stabilizerEquiv :
    MulAction.stabilizer (E → Fˣ) S ≃* (Component S.toWeak.matroid → Fˣ) :=
  stabilizerOfExchanges S S.toWeak.matroid S.smul_eq_iff

@[simp] theorem stabilizerEquiv_apply (t : MulAction.stabilizer (E → Fˣ) S) (i : E) :
    S.stabilizerEquiv t (component S.toWeak.matroid i) = t.val i := rfl

/-- The projective and primitive stabilizers are the same subgroup
of label units, with the same evaluation on each component. -/
theorem stabilizer_projective (P : WeakCoefficientMatroid F E r) :
    MulAction.stabilizer (E → Fˣ) (projective P) = MulAction.stabilizer (E → Fˣ) P := by
  ext u
  change (projective P).rescale u = projective P ↔ u • P = P
  rw [rescale_projective,projective.injective.eq_iff]

theorem native_map [CommGroupWithZero G] [NullRelation G] [Tract G] (g : Hom F G) :
    (S.map g).toWeak.matroid = S.toWeak.matroid := by
  obtain ⟨P,rfl⟩ := projective.surjective S
  rw [map_projective,native,native,WeakCoefficientMatroid.native_map]

theorem native_rescale : (S.rescale t).toWeak.matroid = S.toWeak.matroid := by
  obtain ⟨P,rfl⟩ := projective.surjective S
  rw [rescale_projective,native,native,WeakCoefficientMatroid.native_smul]

theorem native_relabel [Fintype D] (e : E ≃ D) :
    (S.relabel e).toWeak.matroid = S.toWeak.matroid.mapEquiv e := by
  obtain ⟨P,rfl⟩ := projective.surjective S
  rw [relabel_projective,native,native,WeakCoefficientMatroid.native_relabel]

end ModularCircuits
end Applications.Matroid

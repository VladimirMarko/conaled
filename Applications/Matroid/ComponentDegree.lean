import Applications.Matroid.RescalingParameters

/-! # The component sums of universal label degrees -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Set Coefficients ExchangeNormalization
variable {E : Type*} [Finite E] (M : _root_.Matroid E)

/-- Integers written multiplicatively, with the identity representing zero. -/
abbrev LabelLattice (E : Type*) := E → Multiplicative ℤ

def componentTotals : LabelLattice E →* LabelLattice (Component M) where
  toFun d z := labelProduct d {x | component M x = z}
  map_one' := by ext; simp [labelProduct]
  map_mul' _ _ := by ext; simp [labelProduct,Finset.prod_mul_distrib]

theorem componentTotals_apply (d : LabelLattice E) (z : Component M) :
    (componentTotals M d z).toAdd =
      ∑ x ∈ (toFinite {x | component M x = z}).toFinset, (d x).toAdd :=
  toAdd_prod _ _

theorem componentTotals_character (d : LabelLattice E) (z : Component M)
    [DecidableEq (Component M)] :
    componentTotals M d z =
      character (fun x ↦ if component M x = z then Multiplicative.ofAdd (1 : ℤ) else 1) d := by
  classical
  apply Multiplicative.toAdd.injective
  rw [componentTotals_apply]
  have he : (toFinite (univ : Set E)).toFinset.filter (fun x ↦ component M x = z) =
      (toFinite {x | component M x = z}).toFinset := by ext; simp
  rw [← he,Finset.sum_filter]
  simp only [character,MonoidHom.coe_mk,OneHom.coe_mk,labelProduct,toAdd_prod]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp [toAdd_zpow]

variable {M} {i : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)

theorem componentTotals_degree (u : (UniversalIdyll hE hi)ˣ) :
    componentTotals M (labelDegree hE hi u) = 1 := by
  classical
  induction u using universal_unit_induction hE hi with
  | one => simp
  | sign => simp
  | basis j hj =>
    funext z
    let t : LabelLattice E := fun x ↦ if component M x = z then Multiplicative.ofAdd 1 else 1
    have ht : ConstantOnExchanges M t := by
      intro x y h
      simp only [t,component_eq_of_exchange M h]
    obtain ⟨b,hb⟩ := (labelProduct_constant_iff M t).mpr ht
    rw [componentTotals_character,character_basis,hb _ hj,hb _ hi,div_self']
    rfl
  | mul ha hb => rw [map_mul,map_mul,ha,hb,one_mul]
  | inv ha => rw [map_inv,map_inv,ha,inv_one]

variable {r : ℕ} (c : Choice M r)

include c in
theorem componentTotals_surjective : Function.Surjective (componentTotals M) := by
  classical
  intro t
  refine ⟨fun x ↦ if x = c.rootOf x then t (component M x) else 1,?_⟩
  funext z
  change labelProduct _ _ = t z
  unfold labelProduct
  rw [Finset.prod_eq_single (c.root z)]
  · simp [Choice.rootOf]
  · intro x hx hn
    have h : component M x = z := by simpa using hx
    simp [Choice.rootOf,h,hn]
  simp

include c in
/-- Component sums determine the omitted root coordinates. -/
theorem ext_nonroot {d f : LabelLattice E} (h : componentTotals M d = componentTotals M f)
    (he : ∀ x : c.Nonroot, d x = f x) : d = f := by
  classical
  funext x
  by_cases hx : x = c.rootOf x
  · have hz := congrFun (show componentTotals M (d/f) = 1 by rw [map_div,h,div_self'])
      (component M x)
    change labelProduct _ _ = 1 at hz
    unfold labelProduct at hz
    rw [Finset.prod_eq_single x] at hz
    · exact div_eq_one.mp hz
    · intro y hy hn
      have hxy : component M y = component M x := by simpa using hy
      have hne : y ≠ c.rootOf y := by rwa [Choice.rootOf,hxy,← show x = c.root _ from hx]
      exact div_eq_one.mpr (he ⟨y,hne⟩)
    simp
  exact he ⟨x,hx⟩

end Applications.Matroid.PluckerBand.Realization

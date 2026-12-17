import Applications.Matroid.RescalingClasses

/-! # One free rescaling parameter per nonroot label -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.ExchangeNormalization.Choice
open Coefficients RescalingClasses
variable {E : Type*} {M : _root_.Matroid E} {r : ℕ} (c : Choice M r)

def rootOf (x : E) : E := c.root (component M x)

@[simp] theorem component_rootOf (x : E) : component M (c.rootOf x) = component M x :=
  (c.path x).component_eq.symm

@[simp] theorem rootOf_rootOf (x : E) : c.rootOf (c.rootOf x) = c.rootOf x :=
  congrArg c.root (c.component_rootOf x)

abbrev Nonroot := {x : E // x ≠ c.rootOf x}

@[simp] theorem component_root (z : Component M) : component M (c.root z) = z := by
  induction z using Quotient.inductionOn with
  | _ x => exact c.component_rootOf x

open Classical in
/-- Separate one root per component, including singleton components. -/
def labels : Component M ⊕ c.Nonroot ≃ E :=
  let roots : Component M ≃ {x : E // x = c.rootOf x} :=
    { toFun := fun z ↦ ⟨c.root z,by simp [rootOf]⟩
      invFun := fun x ↦ component M x
      left_inv := c.component_root
      right_inv := fun x ↦ Subtype.ext x.property.symm }
  (Equiv.sumCongr roots (Equiv.refl _)).trans (Equiv.sumCompl _)

theorem card_nonroot [Finite E] :
    Nat.card (Component M) + Nat.card c.Nonroot = Nat.card E := by
  rw [← Nat.card_sum,Nat.card_congr c.labels]

variable {G : Type*} [CommGroup G]

open Classical in
/-- Set the missing root entries to the identity. -/
def fill : (c.Nonroot → G) →* (E → G) where
  toFun t x := if h : x ≠ c.rootOf x then t ⟨x,h⟩ else 1
  map_one' := by ext x; split <;> rfl
  map_mul' t u := by
    funext x
    simp only [Pi.mul_apply]
    split <;> simp

@[simp] theorem fill_root (t : c.Nonroot → G) (x : E) : c.fill t (c.rootOf x) = 1 := by
  simp [fill]

@[simp] theorem fill_nonroot (t : c.Nonroot → G) (x : c.Nonroot) : c.fill t x = t x := by
  simp [fill,x.property]

theorem fill_restrict (t : E → G) (ht : ∀ x, t (c.rootOf x) = 1) :
    c.fill (fun x ↦ t x) = t := by
  funext x
  by_cases h : x = c.rootOf x
  · rw [h,fill_root,ht]
  exact c.fill_nonroot _ ⟨x,h⟩

variable [Finite E] {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- Invert the path weights so these parameters act on the normalized point. -/
def parameters (P : StrongCoefficientMatroid F E r) (h : P.native = M) :
    c.Nonroot → Fˣ := fun x ↦ (weights P c h x)⁻¹

theorem fill_parameters (P : StrongCoefficientMatroid F E r) (h : P.native = M) :
    c.fill (c.parameters P h) = (weights P c h)⁻¹ := by
  apply c.fill_restrict (weights P c h)⁻¹
  intro x
  rw [Pi.inv_apply,inv_eq_one]
  exact Path.weight_trim c.listing P h _ (c.rootOf_rootOf x).symm

theorem parameters_smul (P : StrongCoefficientMatroid F E r) (h : P.native = M)
    (t : c.Nonroot → Fˣ) :
    c.parameters (c.fill t • P) (by rwa [StrongCoefficientMatroid.native_smul]) =
      t * c.parameters P h := by
  funext x
  change ((c.path x).trim.weight _ _ _)⁻¹ = t x * (weights P c h x)⁻¹
  rw [Path.weight_smul c.listing P h]
  change (c.fill t (c.rootOf x) / c.fill t x * weights P c h x)⁻¹ = _
  rw [fill_root,fill_nonroot,one_div,mul_inv,inv_inv]

theorem parameters_map {K : Type*} [CommGroupWithZero K] [NullRelation K] [Tract K]
    (P : StrongCoefficientMatroid F E r) (h : P.native = M) (f : Hom F K) :
    c.parameters (StrongCoefficientMatroid.map f P) (by rwa [StrongCoefficientMatroid.native_map]) =
      Units.map f.toMonoidWithZeroHom.toMonoidHom ∘ c.parameters P h := by
  funext x
  simp only [parameters,weights,Path.weight_map c.listing P h f,Function.comp_apply,map_inv]

theorem parameters_repr (a : RescalingClasses M r F) :
    c.parameters (repr c a).val (repr c a).property = 1 := by
  induction a using Quotient.inductionOn with
  | _ p =>
    funext x
    exact inv_eq_one.mpr (weights_normalize p.val c p.property x)

/-- Split off the label rescaling action, retaining the original labels. -/
def pointEquiv : {P : StrongCoefficientMatroid F E r // P.native = M} ≃
    RescalingClasses M r F × (c.Nonroot → Fˣ) where
  toFun P := (ofRep P.val P.property,c.parameters P.val P.property)
  invFun a := ⟨c.fill a.2 • (repr c a.1).val,by simp [(repr c a.1).property]⟩
  left_inv P := by
    apply Subtype.ext
    change c.fill (c.parameters P.val P.property) • normalize P.val c P.property = P.val
    rw [fill_parameters,normalize,inv_smul_smul]
  right_inv a := by
    apply Prod.ext
    · exact (eq_iff.mpr ⟨c.fill a.2,rfl⟩).trans (ofRep_repr c a.1)
    exact (c.parameters_smul _ (repr c a.1).property a.2).trans
      (by rw [parameters_repr,mul_one])

end Applications.Matroid.ExchangeNormalization.Choice

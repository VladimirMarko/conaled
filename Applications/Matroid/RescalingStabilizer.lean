import Applications.Matroid.Rescaling
import Applications.Matroid.ExchangeComponents
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Stabilizers of the label action on projective matroids -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients
variable {F G E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ} [Finite E]

namespace PluckerCoordinates

theorem rescale_eq_scale_iff (p : PluckerCoordinates F E r) (t : E → Fˣ) (u : Fˣ) :
    p.rescale t = p.scale u ↔ ∀ B, p.IsBase B → labelProduct t B = u := by
  constructor
  · rintro h _ ⟨x, rfl, hx⟩
    rw [labelProduct_range t (p.injective_of_ne_zero hx)]
    apply Units.ext
    apply mul_right_cancel₀ hx
    exact congrArg (fun q : PluckerCoordinates F E r ↦ q x) h
  · intro h
    ext x
    rw [rescale_apply, scale_apply]
    by_cases hx : p x = 0
    · rw [hx, mul_zero, mul_zero]
    rw [← labelProduct_range t (p.injective_of_ne_zero hx), h _ ⟨x, rfl, hx⟩]

theorem rescale_eq_self_iff (p : PluckerCoordinates F E r) (t : E → Fˣ) :
    p.rescale t = p ↔ ∀ B, p.IsBase B → labelProduct t B = 1 := by
  simpa only [scale_one] using rescale_eq_scale_iff p t 1

end PluckerCoordinates

/-- Once the fixed-point criterion is known, evaluation gives a group
isomorphism independently of how the action was presented. -/
def stabilizerOfExchanges {X : Type*} [MulAction (E → Fˣ) X] (P : X)
    (M : _root_.Matroid E) (h : ∀ t : E → Fˣ, t • P = P ↔ ConstantOnExchanges M t) :
    MulAction.stabilizer (E → Fˣ) P ≃* (Component M → Fˣ) where
  toFun t := Quotient.lift t.val (fun _ _ he ↦
    ((h t.val).mp t.property).eq (Quotient.sound he))
  invFun u := ⟨u ∘ component M, (h _).mpr
    (fun _ _ h ↦ congrArg u (component_eq_of_exchange _ h))⟩
  left_inv _ := rfl
  right_inv u := by
    funext x
    induction x using Quotient.inductionOn with | _ => rfl
  map_mul' _ _ := by
    funext x
    induction x using Quotient.inductionOn with | _ => rfl

omit [Finite E] in
theorem mapEquiv_refl (M : _root_.Matroid E) : M.mapEquiv (Equiv.refl E) = M := by
  apply _root_.Matroid.ext_indep
  · simp
  · intro I _
    simp

section Transport
variable {X Y : Type*} [MulAction (E → Fˣ) X] [MulAction (D → Gˣ) Y]
  {P : X} {Q : Y} {M : _root_.Matroid E} {N : _root_.Matroid D}
  (h : ∀ t : E → Fˣ, t • P = P ↔ ConstantOnExchanges M t)
  (k : ∀ t : D → Gˣ, t • Q = Q ↔ ConstantOnExchanges N t)
  (e : E ≃ D) (he : N = M.mapEquiv e) (φ : Fˣ →* Gˣ)

/-- Transport a stabilizing family along both a relabelling and a map of units. -/
def transportStabilizer : MulAction.stabilizer (E → Fˣ) P →*
    MulAction.stabilizer (D → Gˣ) Q where
  toFun t := ⟨fun y ↦ φ (t.val (e.symm y)), (k _).mpr (by
    intro a b hab
    apply congrArg φ
    apply (h t.val).mp t.property
    apply (exchangePair_map M e he _ _).mpr
    simpa using hab)⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one φ)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul φ _ _)

omit [Finite E] [Tract F] [Tract G] [NullRelation F] [NullRelation G] in
theorem stabilizer_natural (t : MulAction.stabilizer (E → Fˣ) P) (a : Component M) :
    stabilizerOfExchanges Q N k (transportStabilizer h k e he φ t) (componentEquiv M e he a) =
      φ (stabilizerOfExchanges P M h t a) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    change φ (t.val (e.symm (e x))) = φ (t.val x)
    rw [e.symm_apply_apply]

end Transport

namespace WeakCoefficientMatroid
variable (P : WeakCoefficientMatroid F E r)

theorem smul_eq_iff_product (t : E → Fˣ) :
    t • P = P ↔ ∃ u, ∀ B, P.native.IsBase B → labelProduct t B = u := by
  induction P using Quotient.inductionOn with
  | _ p =>
    change mk (p.val.rescale t) (p.property.rescale t) = mk p.val p.property ↔ _
    rw [mk_eq_mk, PluckerCoordinates.ScalarEquivalent]
    exact exists_congr (fun u ↦ p.val.rescale_eq_scale_iff t u)

theorem smul_eq_iff (t : E → Fˣ) :
    t • P = P ↔ ConstantOnExchanges P.native t :=
  (P.smul_eq_iff_product t).trans (labelProduct_constant_iff P.native t)

def stabilizerEquiv :
    MulAction.stabilizer (E → Fˣ) P ≃* (Component P.native → Fˣ) :=
  stabilizerOfExchanges P P.native P.smul_eq_iff

@[simp] theorem stabilizerEquiv_apply (t : MulAction.stabilizer (E → Fˣ) P) (x : E) :
    P.stabilizerEquiv t (component P.native x) = t.val x := rfl

def stabilizerRelabel [Finite D] (e : E ≃ D) :
    MulAction.stabilizer (E → Fˣ) P →* MulAction.stabilizer (D → Fˣ) (relabel e P) :=
  transportStabilizer P.smul_eq_iff (relabel e P).smul_eq_iff e
    (native_relabel e P) (MonoidHom.id _)

theorem stabilizerEquiv_relabel [Finite D] (e : E ≃ D)
    (t : MulAction.stabilizer (E → Fˣ) P) (a : Component P.native) :
    (relabel e P).stabilizerEquiv (P.stabilizerRelabel e t)
      (componentEquiv P.native e (native_relabel e P) a) = P.stabilizerEquiv t a :=
  stabilizer_natural P.smul_eq_iff (relabel e P).smul_eq_iff e
    (native_relabel e P) (MonoidHom.id _) t a

def stabilizerMap (f : Hom F G) : MulAction.stabilizer (E → Fˣ) P →*
    MulAction.stabilizer (E → Gˣ) (map f P) :=
  transportStabilizer P.smul_eq_iff (map f P).smul_eq_iff (Equiv.refl E)
    (by rw [native_map, mapEquiv_refl]) (Units.map f.toMonoidWithZeroHom.toMonoidHom)

theorem stabilizerEquiv_map (f : Hom F G)
    (t : MulAction.stabilizer (E → Fˣ) P) (x : E) :
    (map f P).stabilizerEquiv (P.stabilizerMap f t) (component (map f P).native x) =
      Units.map f.toMonoidWithZeroHom.toMonoidHom (P.stabilizerEquiv t (component P.native x)) :=
  rfl

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid
variable (P : StrongCoefficientMatroid F E r)

theorem smul_eq_iff_product (t : E → Fˣ) :
    t • P = P ↔ ∃ u, ∀ B, P.native.IsBase B → labelProduct t B = u := by
  rw [← toWeak_injective.eq_iff, toWeak_smul, WeakCoefficientMatroid.smul_eq_iff_product,
    native_toWeak]

theorem smul_eq_iff (t : E → Fˣ) :
    t • P = P ↔ ConstantOnExchanges P.native t :=
  (P.smul_eq_iff_product t).trans (labelProduct_constant_iff P.native t)

def stabilizerEquiv :
    MulAction.stabilizer (E → Fˣ) P ≃* (Component P.native → Fˣ) :=
  stabilizerOfExchanges P P.native P.smul_eq_iff

@[simp] theorem stabilizerEquiv_apply (t : MulAction.stabilizer (E → Fˣ) P) (x : E) :
    P.stabilizerEquiv t (component P.native x) = t.val x := rfl

def stabilizerRelabel [Finite D] (e : E ≃ D) :
    MulAction.stabilizer (E → Fˣ) P →* MulAction.stabilizer (D → Fˣ) (relabel e P) :=
  transportStabilizer P.smul_eq_iff (relabel e P).smul_eq_iff e
    (native_relabel e P) (MonoidHom.id _)

theorem stabilizerEquiv_relabel [Finite D] (e : E ≃ D)
    (t : MulAction.stabilizer (E → Fˣ) P) (a : Component P.native) :
    (relabel e P).stabilizerEquiv (P.stabilizerRelabel e t)
      (componentEquiv P.native e (native_relabel e P) a) = P.stabilizerEquiv t a :=
  stabilizer_natural P.smul_eq_iff (relabel e P).smul_eq_iff e
    (native_relabel e P) (MonoidHom.id _) t a

def stabilizerMap (f : Hom F G) : MulAction.stabilizer (E → Fˣ) P →*
    MulAction.stabilizer (E → Gˣ) (map f P) :=
  transportStabilizer P.smul_eq_iff (map f P).smul_eq_iff (Equiv.refl E)
    (by rw [native_map, mapEquiv_refl]) (Units.map f.toMonoidWithZeroHom.toMonoidHom)

theorem stabilizerEquiv_map (f : Hom F G)
    (t : MulAction.stabilizer (E → Fˣ) P) (x : E) :
    (map f P).stabilizerEquiv (P.stabilizerMap f t) (component (map f P).native x) =
      Units.map f.toMonoidWithZeroHom.toMonoidHom (P.stabilizerEquiv t (component P.native x)) :=
  rfl

end StrongCoefficientMatroid
end Applications.Matroid

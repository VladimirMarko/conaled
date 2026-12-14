import Applications.Matroid.GrassmannPlucker

/-! # Label units acting on projective coefficient matroids -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Applications.Matroid
open Coefficients
variable {F G E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ}

namespace PluckerCoordinates

theorem rescale_isBase (p : PluckerCoordinates F E r) (t : E → Fˣ) (B : Set E) :
    (p.rescale t).IsBase B ↔ p.IsBase B := by
  simp only [IsBase, rescale_apply, ne_eq, mul_eq_zero, Units.ne_zero, false_or]

theorem ThreeTerm.rescale {p : PluckerCoordinates F E r} (hp : p.ThreeTerm) (t : E → Fˣ) :
    (p.rescale t).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hxy
    have h := Tract.scale ((∏ i, t (x i)) * (∏ j, t (y j))) (hp x y hxy)
    simpa only [NullFamily, Multiset.map_map, Function.comp_def, ← relationTerms_rescale] using h

theorem Weak.rescale {p : PluckerCoordinates F E r} (hp : p.Weak) (t : E → Fˣ) :
    (p.rescale t).Weak := by
  refine ⟨?_, hp.2.rescale t⟩
  simpa only [_root_.Matroid.ExchangeProperty, rescale_isBase] using hp.1

theorem native_rescale [Finite E] {p : PluckerCoordinates F E r} (hp : p.Weak) (t : E → Fˣ) :
    (p.rescale t).native (hp.rescale t) = p.native hp := by
  apply _root_.Matroid.ext_isBase
  · rfl
  · intro B _
    exact rescale_isBase p t B

theorem ScalarEquivalent.rescale {p q : PluckerCoordinates F E r} (h : p.ScalarEquivalent q)
    (t : E → Fˣ) : (p.rescale t).ScalarEquivalent (q.rescale t) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨u, ?_⟩
  ext x
  simp only [rescale_apply, scale_apply]
  ac_rfl

theorem map_rescale (p : PluckerCoordinates F E r) (t : E → Fˣ) (f : Hom F G) :
    (p.rescale t).map f = (p.map f).rescale
      (fun i ↦ Units.map f.toMonoidWithZeroHom.toMonoidHom (t i)) := by
  ext x
  simp [Units.coe_prod]

theorem relabel_rescale (p : PluckerCoordinates F E r) (t : E → Fˣ) (e : E ≃ D) :
    (p.rescale t).relabel e = (p.relabel e).rescale (t ∘ e.symm) := by
  ext x
  rfl

/-- A coordinate law stable under rescaling inherits the label action after
quotienting by one common unit. -/
@[instance_reducible] def rescaleAction (P : PluckerCoordinates F E r → Prop)
    (h : ∀ {p}, P p → ∀ t, P (p.rescale t)) :
    MulAction (E → Fˣ) (Quotient (restrictedScalarSetoid P)) where
  smul t := Quotient.map (fun p ↦ ⟨p.val.rescale t, h p.property t⟩)
    (fun _ _ he ↦ ScalarEquivalent.rescale he t)
  one_smul q := by
    induction q using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change (p.val.rescale (fun _ ↦ 1)).ScalarEquivalent p.val
      rw [rescale_one]
      exact scalarEquivalent_refl _
  mul_smul s t q := by
    induction q using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change (p.val.rescale (fun i ↦ s i * t i)).ScalarEquivalent ((p.val.rescale t).rescale s)
      rw [rescale_mul]
      exact scalarEquivalent_refl _

end PluckerCoordinates

namespace WeakCoefficientMatroid

instance : MulAction (E → Fˣ) (WeakCoefficientMatroid F E r) :=
  PluckerCoordinates.rescaleAction _ (fun h ↦ PluckerCoordinates.Weak.rescale h)

@[simp] theorem smul_mk (t : E → Fˣ) (p : PluckerCoordinates F E r) (hp : p.Weak) :
    t • mk p hp = mk (p.rescale t) (hp.rescale t) := rfl

@[simp] theorem native_smul [Finite E] (t : E → Fˣ) (M : WeakCoefficientMatroid F E r) :
    (t • M).native = M.native := by
  induction M using Quotient.inductionOn with
  | _ p => exact PluckerCoordinates.native_rescale p.property t

theorem map_smul (t : E → Fˣ) (M : WeakCoefficientMatroid F E r) (f : Hom F G) :
    map f (t • M) =
      (fun i ↦ Units.map f.toMonoidWithZeroHom.toMonoidHom (t i)) • map f M := by
  induction M using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.map_rescale]
    exact PluckerCoordinates.scalarEquivalent_refl _

theorem relabel_smul [Finite E] (t : E → Fˣ) (M : WeakCoefficientMatroid F E r) (e : E ≃ D) :
    relabel e (t • M) = (t ∘ e.symm) • relabel e M := by
  induction M using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.relabel_rescale]
    exact PluckerCoordinates.scalarEquivalent_refl _

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid

instance : MulAction (E → Fˣ) (StrongCoefficientMatroid F E r) :=
  PluckerCoordinates.rescaleAction _ (fun h ↦ PluckerCoordinates.Strong.rescale h)

@[simp] theorem smul_mk (t : E → Fˣ) (p : PluckerCoordinates F E r) (hp : p.Strong) :
    t • mk p hp = mk (p.rescale t) (hp.rescale t) := rfl

def toWeak : StrongCoefficientMatroid F E r → WeakCoefficientMatroid F E r :=
  Quotient.map (fun p ↦ ⟨p.val, p.property.weak⟩) (fun _ _ h ↦ h)

theorem toWeak_injective : Function.Injective (toWeak (F := F) (E := E) (r := r)) := by
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      intro h
      change WeakCoefficientMatroid.mk p.val p.property.weak =
        WeakCoefficientMatroid.mk q.val q.property.weak at h
      exact Quotient.sound (WeakCoefficientMatroid.mk_eq_mk.mp h)

@[simp] theorem toWeak_mk (p : PluckerCoordinates F E r) (hp : p.Strong) :
    (mk p hp).toWeak = WeakCoefficientMatroid.mk p hp.weak := rfl

@[simp] theorem toWeak_map (f : Hom F G) (M : StrongCoefficientMatroid F E r) :
    (map f M).toWeak = WeakCoefficientMatroid.map f M.toWeak := by
  induction M using Quotient.inductionOn with | _ p => rfl

@[simp] theorem native_toWeak [Finite E] (M : StrongCoefficientMatroid F E r) :
    M.toWeak.native = M.native := by
  induction M using Quotient.inductionOn with | _ p => rfl

@[simp] theorem toWeak_smul (t : E → Fˣ) (M : StrongCoefficientMatroid F E r) :
    (t • M).toWeak = t • M.toWeak := by
  induction M using Quotient.inductionOn with | _ p => rfl

@[simp] theorem native_smul [Finite E] (t : E → Fˣ) (M : StrongCoefficientMatroid F E r) :
    (t • M).native = M.native := by
  rw [← native_toWeak, toWeak_smul, WeakCoefficientMatroid.native_smul, native_toWeak]

theorem map_smul (t : E → Fˣ) (M : StrongCoefficientMatroid F E r) (f : Hom F G) :
    map f (t • M) =
      (fun i ↦ Units.map f.toMonoidWithZeroHom.toMonoidHom (t i)) • map f M := by
  apply toWeak_injective
  rw [toWeak_map, toWeak_smul, WeakCoefficientMatroid.map_smul, toWeak_smul, toWeak_map]

theorem relabel_smul (t : E → Fˣ) (M : StrongCoefficientMatroid F E r) (e : E ≃ D) :
    relabel e (t • M) = (t ∘ e.symm) • relabel e M := by
  induction M using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [PluckerCoordinates.relabel_rescale]
    exact PluckerCoordinates.scalarEquivalent_refl _

end StrongCoefficientMatroid
end Applications.Matroid

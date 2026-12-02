import Applications.Geometry.PointedMonoidAlgebra
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero
import Mathlib.RingTheory.Localization.Basic

/-!
# Pointed localization and contracted integral extension

Native multiplicative localization retains zero, including when a denominator
is zero. Contracted ring extension commutes with this localization.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v w
namespace PointedMonoidLocalization
open PointedMonoidAlgebra
variable {A : Type u} [CommMonoidWithZero A] (S : Submonoid A)
/-- The canonical pointed localization map. -/
def of : A →*₀ Localization S :=
  { toFun := Localization.monoidOf S
    map_one' := map_one (Localization.monoidOf S)
    map_mul' := (Localization.monoidOf S).map_mul
    map_zero' := (Localization.monoidOf S).map_zero }
variable {B : Type v} [CommMonoidWithZero B]
/-- Extend a pointed map that inverts the denominators. -/
def lift (f : A →*₀ B) (h : ∀ s : S, IsUnit (f s)) : Localization S →*₀ B :=
  (Localization.monoidOf S).lift₀ f h
@[simp] theorem lift_of (f : A →*₀ B) (h : ∀ s : S, IsUnit (f s)) (a : A) :
    lift S f h (of S a) = f a :=
  (Localization.monoidOf S).lift_eq (g := f.toMonoidHom) h a
@[ext] theorem hom_ext {f g : Localization S →*₀ B}
    (h : ∀ a, f (of S a) = g (of S a)) : f = g := by
  apply MonoidWithZeroHom.toMonoidHom_injective
  exact (Localization.monoidOf S).epic_of_localizationMap (MonoidHom.ext h)
/-- The pointed localization universal property as an equivalence of maps. -/
def homEquiv : (Localization S →*₀ B) ≃
    { f : A →*₀ B // ∀ s : S, IsUnit (f s) } where
  toFun f := ⟨f.comp (of S), fun s => ((Localization.monoidOf S).map_units s).map f⟩
  invFun f := lift S f.val f.property
  left_inv f := by apply hom_ext; intro a; simp
  right_inv f := by apply Subtype.ext; ext a; simp

/-- Images of the monoid denominators in the contracted extension. -/
def ringDenominators : Submonoid (Extension A) := S.map (unit A).toMonoidHom
/-- Ordinary ring localization at the image of the denominators. -/
abbrev RingLocalization := Localization (ringDenominators S)
/-- Fractions mapped into the localized contracted ring. -/
def toRingLocalization : Localization S →*₀ RingLocalization S :=
  lift S (B := RingLocalization S) ((algebraMap (Extension A) (RingLocalization S)).toMonoidWithZeroHom.comp (unit A))
    (fun s => IsLocalization.map_units (M := ringDenominators S) (RingLocalization S)
      ⟨unit A s, ⟨s, s.property, rfl⟩⟩)
/-- Extend localized monoid fractions by integer linearity. -/
def extensionToLocalization : Extension (Localization S) →+* RingLocalization S :=
  PointedMonoidAlgebra.lift (R := RingLocalization S) (toRingLocalization S)
/-- The inverse map obtained from the ring localization universal property. -/
def localizationToExtension : RingLocalization S →+* Extension (Localization S) :=
  IsLocalization.lift (M := ringDenominators S) (S := RingLocalization S) (g := map (of S)) (by
    rintro ⟨_, a, ha, rfl⟩
    simpa [of] using ((Localization.monoidOf S).map_units ⟨a, ha⟩).map (unit (Localization S)))
@[simp] theorem extensionToLocalization_unit_of (a : A) :
    extensionToLocalization S (unit _ (of S a)) =
      algebraMap (Extension A) (RingLocalization S) (unit A a) := by
  simp [extensionToLocalization, toRingLocalization]
@[simp] theorem localizationToExtension_algebraMap (x : Extension A) :
    localizationToExtension S (algebraMap (Extension A) (RingLocalization S) x) =
      map (of S) x := IsLocalization.lift_eq _ _

/-- Contracted integral extension commutes with arbitrary monoid localization. -/
def ringEquiv : Extension (Localization S) ≃+* RingLocalization S := by
  refine RingEquiv.ofRingHom (extensionToLocalization S) (localizationToExtension S) ?_ ?_
  · apply IsLocalization.ringHom_ext (ringDenominators S) (S := RingLocalization S) (P := RingLocalization S)
    apply PointedMonoidAlgebra.hom_ext (M := A) (R := RingLocalization S)
    intro a
    simp
  · apply PointedMonoidAlgebra.hom_ext
    have h : ((localizationToExtension S).toMonoidWithZeroHom.comp
        (toRingLocalization S)) = unit (Localization S) := by
      apply hom_ext
      intro a
      simp [toRingLocalization]
    intro a
    simpa [extensionToLocalization] using congrArg (fun f => f a) h
/-- A denominator-preserving map induces a map of pointed localizations. -/
def map {T : Submonoid B} (f : A →*₀ B) (hf : ∀ a ∈ S, f a ∈ T) :
    Localization S →*₀ Localization T :=
  lift S ((of T).comp f) (fun a => (Localization.monoidOf T).map_units ⟨f a, hf a a.property⟩)

@[simp] theorem map_of {T : Submonoid B} (f : A →*₀ B)
    (hf : ∀ a ∈ S, f a ∈ T) (a : A) : map S f hf (of S a) = of T (f a) :=
  lift_of S _ _ a

@[simp] theorem map_id :
    map S (T := S) (MonoidWithZeroHom.id A) (fun _ h => h) =
      MonoidWithZeroHom.id (Localization S) := by
  apply hom_ext
  intro a
  simp

/-- Induced localization maps preserve composition. -/
theorem map_comp {T : Submonoid B} {C : Type w} [CommMonoidWithZero C]
    {U : Submonoid C} (f : A →*₀ B) (g : B →*₀ C)
    (hf : ∀ a ∈ S, f a ∈ T) (hg : ∀ b ∈ T, g b ∈ U) :
    map S (g.comp f) (fun a ha => hg (f a) (hf a ha)) =
      (map T g hg).comp (map S f hf) := by
  apply hom_ext
  intro a
  simp

/-- The corresponding map of ordinary localized contracted rings. -/
def ringMap {T : Submonoid B} (f : A →*₀ B) (hf : ∀ a ∈ S, f a ∈ T) :
    RingLocalization S →+* RingLocalization T :=
  IsLocalization.lift (M := ringDenominators S) (S := RingLocalization S) (P := RingLocalization T)
    (g := (algebraMap (Extension B) (RingLocalization T)).comp (PointedMonoidAlgebra.map f)) (by
      rintro ⟨_, a, ha, rfl⟩
      simpa using IsLocalization.map_units (M := ringDenominators T) (RingLocalization T)
        ⟨unit B (f a), ⟨f a, hf a ha, rfl⟩⟩)

@[simp] theorem ringMap_algebraMap {T : Submonoid B} (f : A →*₀ B)
    (hf : ∀ a ∈ S, f a ∈ T) (a : Extension A) :
    ringMap S f hf (algebraMap (Extension A) (RingLocalization S) a) =
      algebraMap (Extension B) (RingLocalization T) (PointedMonoidAlgebra.map f a) :=
  IsLocalization.lift_eq _ _

/-- Naturality of the ring comparison for every denominator-preserving pointed map. -/
theorem ringEquiv_natural {T : Submonoid B} (f : A →*₀ B)
    (hf : ∀ a ∈ S, f a ∈ T) :
    (ringEquiv T).toRingHom.comp (PointedMonoidAlgebra.map (map S f hf)) =
      (ringMap S f hf).comp (ringEquiv S).toRingHom := by
  apply PointedMonoidAlgebra.hom_ext (M := Localization S) (R := RingLocalization T)
  have h : ((ringEquiv T).toRingHom.toMonoidWithZeroHom.comp
      ((unit (Localization T)).comp (map S f hf))) =
        ((ringMap S f hf).toMonoidWithZeroHom.comp (toRingLocalization S)) := by
    apply hom_ext S (B := RingLocalization T)
    intro a
    simp [ringEquiv, toRingLocalization]
  intro a
  simpa [ringEquiv, extensionToLocalization] using congrArg (fun g => g a) h

/-- Localizing a pointed monoid collapses exactly when a denominator is zero. -/
theorem subsingleton_iff : Subsingleton (Localization S) ↔ 0 ∈ S :=
  (Localization.monoidOf S).subsingleton_iff

/-- Nilpotent denominators give the empty affine case of the future spectrum. -/
theorem powers_subsingleton {a : A} {n : ℕ} (h : a ^ n = 0) :
    Subsingleton (Localization (Submonoid.powers a)) :=
  (subsingleton_iff _).mpr ⟨n, h⟩

end PointedMonoidLocalization

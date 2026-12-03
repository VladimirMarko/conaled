import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! Reduced closed subschemes and their universal property for reduced sources.
The preimage comparison is a morphism, not an identification with a scheme pullback. -/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.ReducedClosed
open IdealSheafData
universe u
variable {X Y : Scheme.{u}}

/-- The reduced induced scheme structure on a closed subset. -/
abbrev scheme (Z : TopologicalSpace.Closeds X) : Scheme.{u} := (vanishingIdeal Z).subscheme
/-- Its canonical closed immersion. -/
abbrev ι (Z : TopologicalSpace.Closeds X) : scheme Z ⟶ X := (vanishingIdeal Z).subschemeι

instance (Z : TopologicalSpace.Closeds X) : IsReduced (scheme Z) := by
  have h (U : X.affineOpens) : IsReduced ((vanishingIdeal Z).subschemeCover.openCover.X U) := by
    change IsReduced (Spec (.of (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U)))
    have hr : ((vanishingIdeal Z).ideal U).IsRadical := by
      rw [vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    have : _root_.IsReduced (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U) :=
      (RingHom.ker_isRadical_iff_reduced_of_surjective
        (f := Ideal.Quotient.mk ((vanishingIdeal Z).ideal U)) Ideal.Quotient.mk_surjective).mp
          (by simpa using hr)
    infer_instance
  exact @IsReduced.of_openCover _ (vanishingIdeal Z).subschemeCover.openCover h

@[simp] lemma range_ι (Z : TopologicalSpace.Closeds X) : Set.range (ι Z) = Z := by
  simp [ι, range_subschemeι]

/-- The schematic image of a reduced source is reduced, without quasi-compactness. -/
lemma ker_eq_vanishingIdeal (f : X ⟶ Y) [IsReduced X] :
    f.ker = vanishingIdeal (TopologicalSpace.Closeds.closure (Set.range f)) := by
  simpa [Scheme.nilradical_eq_bot] using
    (map_vanishingIdeal f (⊤ : TopologicalSpace.Closeds X))

lemma vanishingIdeal_le_ker (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsReduced X] (h : Set.range f ⊆ Z) : vanishingIdeal Z ≤ f.ker := by
  rw [ker_eq_vanishingIdeal]
  exact vanishingIdeal_antimono (TopologicalSpace.Closeds.closure_le.mpr h)

/-- Factor a map from a reduced source through its closed image containment. -/
def lift (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsReduced X] (h : Set.range f ⊆ Z) : X ⟶ scheme Z :=
  IsClosedImmersion.lift (ι Z) f (by simpa using vanishingIdeal_le_ker Z f h)

@[reassoc (attr := simp)]
lemma lift_ι (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsReduced X] (h : Set.range f ⊆ Z) : lift Z f h ≫ ι Z = f :=
  IsClosedImmersion.lift_fac (ι Z) f _

lemma lift_unique (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsReduced X] (h : Set.range f ⊆ Z) (g : X ⟶ scheme Z) (hg : g ≫ ι Z = f) :
    g = lift Z f h := by
  apply (cancel_mono (ι Z)).mp
  simp [hg]

/-- Every reduced closed immersion with this support identifies with the canonical one. -/
def ofClosedImmersionIso (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsClosedImmersion f] [IsReduced X] (h : Set.range f = Z) : X ≅ scheme Z := by
  have hi : IsIso (lift Z f h.le) := by
    apply IsClosedImmersion.isIso_of_ker_eq f (ι Z) _ (lift_ι Z f h.le)
    rw [ker_eq_vanishingIdeal, h]
    simp only [ι, ker_subschemeι]
    congr 1
    exact SetLike.coe_injective Z.isClosed.closure_eq
  exact asIso (lift Z f h.le)

@[reassoc (attr := simp)]
lemma ofClosedImmersionIso_hom_ι (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y)
    [IsClosedImmersion f] [IsReduced X] (h : Set.range f = Z) :
    (ofClosedImmersionIso Z f h).hom ≫ ι Z = f := lift_ι Z f h.le

/-- Reduced inverse images map to the original reduced closed subscheme. -/
def preimageMap (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y) :
    scheme (Z.preimage f.continuous) ⟶ scheme Z :=
  lift Z (ι (Z.preimage f.continuous) ≫ f) (by
    rintro _ ⟨x, rfl⟩
    exact x.property)

@[reassoc (attr := simp)]
lemma preimageMap_ι (Z : TopologicalSpace.Closeds Y) (f : X ⟶ Y) :
    preimageMap Z f ≫ ι Z = ι (Z.preimage f.continuous) ≫ f :=
  lift_ι _ _ _

end AlgebraicGeometry.Scheme.ReducedClosed

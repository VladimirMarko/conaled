import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Sites.Equivalence
import SquareKit.SheafifiedYoneda
import SquareKit.SheafFunction
import SquareKit.SheafSliceFunction
import SquareKit.SheafDependentProduct

/-! A universe-controlled big Zariski site retaining every scheme over a fixed base. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace OrdinarySchemeSite
open CategoryTheory Limits AlgebraicGeometry Opposite
universe u
variable (S : Scheme.{u})
abbrev Site := ULiftHom.{u+1} (Over S)
abbrev topology : GrothendieckTopology (Site S) :=
  (ULiftHom.down : Site S ⥤ Over S).inducedTopology (Scheme.zariskiTopology.over S)
abbrev Ambient := Sheaf (topology S) (Type (u+1))

instance : (ULiftHom.down : Site S ⥤ Over S).Full :=
  (ULiftHom.equiv : Over S ≌ Site S).fullyFaithfulInverse.full
instance : (ULiftHom.down : Site S ⥤ Over S).Faithful :=
  (ULiftHom.equiv : Over S ≌ Site S).fullyFaithfulInverse.faithful
instance : (ULiftHom.up : Over S ⥤ Site S).Full :=
  (ULiftHom.equiv : Over S ≌ Site S).fullyFaithfulFunctor.full
instance : (ULiftHom.up : Over S ⥤ Site S).Faithful :=
  (ULiftHom.equiv : Over S ≌ Site S).fullyFaithfulFunctor.faithful
instance : (topology S).Subcanonical :=
  GrothendieckTopology.subcanonical_of_full_of_faithful
    (ULiftHom.down : Site S ⥤ Over S) (topology S) (Scheme.zariskiTopology.over S)

/-- All over-base geometric maps, embedded into Zariski sheaves. -/
abbrev embedding : Over S ⥤ Ambient S := ULiftHom.up ⋙ (topology S).yoneda
abbrev representable (X : Over S) : Ambient S := (embedding S).obj X
instance : (embedding S).Full := inferInstance
instance : (embedding S).Faithful := inferInstance
instance : PreservesFiniteLimits (ULiftHom.up : Over S ⥤ Site S) :=
  inferInstanceAs (PreservesFiniteLimits (ULiftHom.equiv : Over S ≌ Site S).functor)
instance : PreservesFiniteLimits (embedding S) := inferInstance

abbrev sheafifiedEmbedding : Over S ⥤ Ambient S :=
  ULiftHom.up ⋙ SquareKit.SheafifiedYoneda.functor (topology S)
def sheafifiedComparison : sheafifiedEmbedding S ≅ embedding S :=
  Functor.isoWhiskerLeft ULiftHom.up (SquareKit.SheafifiedYoneda.subcanonicalIso _)
instance : (sheafifiedEmbedding S).Full := Functor.Full.of_iso (sheafifiedComparison S).symm
instance : (sheafifiedEmbedding S).Faithful := Functor.Faithful.of_iso (sheafifiedComparison S).symm
instance : PreservesFiniteLimits (sheafifiedEmbedding S) :=
  preservesFiniteLimits_of_natIso (sheafifiedComparison S).symm

def homEquiv (X Y : Over S) : (X ⟶ Y) ≃ (representable S X ⟶ representable S Y) :=
  (Functor.FullyFaithful.ofFullyFaithful (embedding S)).homEquiv

def recover {X Y : Over S} (f : representable S X ⟶ representable S Y) : X ⟶ Y :=
  (homEquiv S X Y).symm f
@[simp] theorem recover_map {X Y : Over S} (f : X ⟶ Y) :
    recover S ((embedding S).map f) = f := (homEquiv S X Y).symm_apply_apply f
@[simp] theorem map_recover {X Y : Over S} (f : representable S X ⟶ representable S Y) :
    (embedding S).map (recover S f) = f := (homEquiv S X Y).apply_symm_apply f

theorem recover_unique {X Y : Over S} (f : representable S X ⟶ representable S Y) :
    ∃! g : X ⟶ Y, (embedding S).map g = f := by
  refine ⟨recover S f, map_recover S f, ?_⟩
  intro g hg
  exact (recover_map S g).symm.trans (congrArg (recover S) hg)

@[simp] theorem recover_comp {X Y Z : Over S}
    (f : representable S X ⟶ representable S Y) (g : representable S Y ⟶ representable S Z) :
    recover S (f ≫ g) = recover S f ≫ recover S g := by
  apply (embedding S).map_injective
  rw [Functor.map_comp, map_recover, map_recover, map_recover]

theorem map_stage {X Y U : Over S} (f : X ⟶ Y) (x : U ⟶ X) :
    ((embedding S).map f).hom.app (op (ULiftHom.objUp U)) (ULift.up x) = ULift.up (x ≫ f) := rfl

theorem recover_stage {X Y U : Over S} (f : representable S X ⟶ representable S Y) (x : U ⟶ X) :
    f.hom.app (op (ULiftHom.objUp U)) (ULift.up x) = ULift.up (x ≫ recover S f) := by
  nth_rw 1 [← map_recover S f]
  rfl

/-- Product comparison is over S, so its underlying geometry is a relative product. -/
abbrev productComparison (X Y : Over S) : representable S (X ⨯ Y) ≅
    representable S X ⨯ representable S Y := asIso (prodComparison (embedding S) X Y)
abbrev terminalComparison : representable S (⊤_ Over S) ≅ ⊤_ Ambient S :=
  asIso (Limits.terminalComparison (embedding S))

instance : (ULiftHom.up : Over S ⥤ Site S).IsDenseSubsite
    (Scheme.zariskiTopology.over S) (topology S) :=
  inferInstanceAs ((ULiftHom.equiv : Over S ≌ Site S).functor.IsDenseSubsite
    (Scheme.zariskiTopology.over S)
      ((ULiftHom.equiv : Over S ≌ Site S).inverse.inducedTopology (Scheme.zariskiTopology.over S)))

/-- Transport actual covering families, independently of subcanonicity. -/
theorem lift_cover {I : Type (u+1)} {X : Over S} {U : I → Over S} (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ (Scheme.zariskiTopology.over S) X) :
    Sieve.ofArrows (fun i => (ULiftHom.up : Over S ⥤ Site S).obj (U i))
      (fun i => (ULiftHom.up : Over S ⥤ Site S).map (f i)) ∈
      topology S ((ULiftHom.up : Over S ⥤ Site S).obj X) := by
  have h := ((ULiftHom.up : Over S ⥤ Site S).functorPushforward_mem_iff
    (Scheme.zariskiTopology.over S) (topology S)).mpr hf
  simpa only [Sieve.functorPushforward_ofArrows] using h

/-- The existing sheafification-cover theorem applies to the same lifted family. -/
theorem sheafified_cover {I : Type (u+1)} {X : Over S} {U : I → Over S} (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ (Scheme.zariskiTopology.over S) X) :
    SquareKit.SheafFamilyCover.JointlyLocallySurjective
      (fun i => (sheafifiedEmbedding S).map (f i)) :=
  SquareKit.SheafifiedYoneda.jointlyLocallySurjective _ _ (lift_cover S f hf)

/-- Ordinary represented families have the same local lifting property. -/
theorem represented_cover {I : Type (u+1)} {X : Over S} {U : I → Over S} (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ (Scheme.zariskiTopology.over S) X) :
    SquareKit.SheafFamilyCover.JointlyLocallySurjective (fun i => (embedding S).map (f i)) := by
  intro V x
  apply (topology S).superset_covering _ ((topology S).pullback_stable x (lift_cover S f hf))
  rintro W k ⟨Z, a, b, ⟨i⟩, hab⟩
  exact ⟨i, a, hab⟩
end OrdinarySchemeSite

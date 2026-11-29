import SquareKit.Lawvere.Sums
import SquareKit.Lawvere.Restriction

/-! Coherent comparison retains the generator isomorphism of a theory interpretation. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.Lawvere.CoherentComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
universe u v u' v' u'' v'' r

/-- An isomorphism of interpretations that respects their specified generators. -/
structure Iso {T : Theory.{u,v}} {U : Theory.{u',v'}} (F G : Hom T U) where
  toNatIso : F.toFunctor ≅ G.toFunctor
  generator : toNatIso.hom.app T.generator ≫ G.generatorIso.hom = F.generatorIso.hom

namespace Iso
variable {T : Theory.{u,v}} {U : Theory.{u',v'}} {F G H : Hom T U}
def refl (F : Hom T U) : Iso F F := ⟨CategoryTheory.Iso.refl _, by simp⟩
def symm (e : Iso F G) : Iso G F := ⟨e.toNatIso.symm, by
  rw [← e.generator]
  simp⟩
def trans (e : Iso F G) (d : Iso G H) : Iso F H :=
  ⟨e.toNatIso ≪≫ d.toNatIso, by
    change (e.toNatIso.hom.app _ ≫ d.toNatIso.hom.app _) ≫ _ = _
    rw [Category.assoc, d.generator, e.generator]⟩

def comp {V : Theory.{u'',v''}} {K L : Hom U V} (e : Iso F G) (d : Iso K L) :
    Iso (Hom.comp F K) (Hom.comp G L) :=
  ⟨isoWhiskerRight e.toNatIso K.toFunctor ≪≫ isoWhiskerLeft G.toFunctor d.toNatIso, by
    change (K.toFunctor.map (e.toNatIso.hom.app _) ≫ d.toNatIso.hom.app _) ≫
      (L.toFunctor.map G.generatorIso.hom ≫ L.generatorIso.hom) =
        K.toFunctor.map F.generatorIso.hom ≫ K.generatorIso.hom
    rw [Category.assoc, ← d.toNatIso.hom.naturality_assoc, d.generator,
      ← K.toFunctor.map_comp_assoc, e.generator]⟩
end Iso

variable {O : Operations.{r}} {T : Theory.{u,v}}

def canonical (f : O.Map T.operations) : Hom O.theory T := Hom.comp f.theoryHom T.skeletonHom

def normalization (F : Hom O.theory T) : Iso F (canonical (Operations.operationMap F)) :=
  ⟨Operations.normalizationIso F, by
    simpa only [canonical, Operations.canonical_generator] using! Operations.normalization_generator F⟩

namespace Iso
variable {F G : Hom O.theory T} (e : Iso F G)

theorem powerComparison (n : Nat) :
    e.toNatIso.hom.app ⟨n⟩ ≫ (Operations.powerComparison G n).hom =
      (Operations.powerComparison F n).hom := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Operations.powerComparison_hom_π,
    Operations.powerComparison_hom_π, ← e.toNatIso.hom.naturality_assoc]
  erw [e.generator]

include e in
theorem operationMap : Operations.operationMap F = Operations.operationMap G := by
  apply Operations.Map.ext
  intro n t
  change (Operations.powerComparison F n).inv ≫ F.toFunctor.map _ ≫ F.generatorIso.hom =
    (Operations.powerComparison G n).inv ≫ G.toFunctor.map _ ≫ G.generatorIso.hom
  apply (cancel_epi (Operations.powerComparison F n).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  rw [← e.powerComparison, Category.assoc, Iso.hom_inv_id_assoc,
    ← e.toNatIso.hom.naturality_assoc]
  erw [e.generator]
end Iso

/-- Equality of normalized operations is exactly generator-respecting natural isomorphism. -/
theorem operationMap_eq_iff (F G : Hom O.theory T) :
    Operations.operationMap F = Operations.operationMap G ↔ Nonempty (Iso F G) := by
  constructor
  · intro h
    exact ⟨(normalization F).trans ((h ▸ normalization G).symm)⟩
  · rintro ⟨e⟩
    exact e.operationMap

def interpretationSetoid (O : Operations.{r}) (T : Theory.{u,v}) : Setoid (Hom O.theory T) where
  r F G := Nonempty (Iso F G)
  iseqv := ⟨fun F => ⟨Iso.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

/-- Strict operation maps classify interpretations up to generator-respecting isomorphism. -/
def interpretationEquiv : Quotient (interpretationSetoid O T) ≃ O.Map T.operations where
  toFun := Quotient.lift Operations.operationMap (fun _ _ ⟨e⟩ => e.operationMap)
  invFun f := Quotient.mk _ (canonical f)
  left_inv := by
    intro F
    induction F using Quotient.inductionOn with
    | h F => exact Quotient.sound ⟨(normalization F).symm⟩
  right_inv f := Operations.operationMap_canonical f

section Precomposition
variable {P : Operations.{u'}} (f : P.Map O) (F : Hom O.theory T)

theorem powerComparison_precomp (n : Nat) :
    Operations.powerComparison (Hom.comp f.theoryHom F) n = Operations.powerComparison F n := by
  apply CategoryTheory.Iso.ext
  apply Pi.hom_ext
  intro i
  rw [Operations.powerComparison_hom_π, Operations.powerComparison_hom_π]
  change F.toFunctor.map (fun _ => f.map (P.var i)) ≫
      (F.toFunctor.map (𝟙 _) ≫ F.generatorIso.hom) = _
  simp only [f.map_var, F.toFunctor.map_id, Category.id_comp]
  rfl

@[simp] theorem operationMap_precomp :
    Operations.operationMap (Hom.comp f.theoryHom F) = f.comp (Operations.operationMap F) := by
  apply Operations.Map.ext
  intro n t
  change (Operations.powerComparison (Hom.comp f.theoryHom F) n).inv ≫
    F.toFunctor.map (fun _ => f.map t) ≫ (F.toFunctor.map (𝟙 _) ≫ F.generatorIso.hom) = _
  rw [powerComparison_precomp, F.toFunctor.map_id, Category.id_comp]
  rfl
end Precomposition

section ArbitrarySource
variable (S : Theory.{u,v})

def skeletonInverse : Hom S S.operations.theory where
  toFunctor := S.skeletonEquivalence.inverse
  preserves := inferInstance
  generatorIso := S.skeletonEquivalence.inverse.mapIso S.generatorIso.symm ≪≫
    (S.skeletonEquivalence.unitIso.app ⟨1⟩).symm

def skeletonUnit : Iso (Hom.comp S.skeletonHom (skeletonInverse S)) (Hom.id S.operations.theory) :=
  ⟨S.skeletonEquivalence.unitIso.symm, by
    change _ ≫ 𝟙 _ = S.skeletonEquivalence.inverse.map S.generatorIso.hom ≫
      (S.skeletonEquivalence.inverse.map S.generatorIso.inv ≫ _)
    simp only [Category.comp_id, ← Functor.map_comp_assoc, CategoryTheory.Iso.hom_inv_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl⟩

def skeletonCounit : Iso (Hom.comp (skeletonInverse S) S.skeletonHom) (Hom.id S) :=
  ⟨S.skeletonEquivalence.counitIso, by
    change _ ≫ 𝟙 _ = S.skeletonEquivalence.functor.map
      (S.skeletonEquivalence.inverse.map S.generatorIso.inv ≫ S.skeletonEquivalence.unitIso.inv.app ⟨1⟩) ≫
        S.generatorIso.hom
    rw [Category.comp_id, Functor.map_comp, Category.assoc]
    rw [← S.skeletonEquivalence.counit_app_functor]
    erw [S.skeletonEquivalence.counitIso.hom.naturality_assoc]
    simp⟩

variable {S} {U : Theory.{u',v'}}

def normalize (F : Hom S U) : S.operations.Map U.operations :=
  Operations.operationMap (Hom.comp S.skeletonHom F)

def realize (f : S.operations.Map U.operations) : Hom S U :=
  Hom.comp (skeletonInverse S) (canonical f)

def realizeNormalize (F : Hom S U) : Iso F (realize (normalize F)) := by
  have h := (Iso.refl (skeletonInverse S)).comp (normalization (Hom.comp S.skeletonHom F))
  have k := (skeletonCounit S).comp (Iso.refl F)
  rw [Hom.comp_assoc, Hom.id_comp] at k
  exact k.symm.trans h

def normalizeRealizeIso (f : S.operations.Map U.operations) :
    Iso (Hom.comp S.skeletonHom (realize f)) (canonical f) := by
  have h := (skeletonUnit S).comp (Iso.refl (canonical f))
  rw [Hom.comp_assoc, Hom.id_comp] at h
  exact h

@[simp] theorem normalize_realize (f : S.operations.Map U.operations) : normalize (realize f) = f := by
  exact (normalizeRealizeIso f).operationMap.trans (Operations.operationMap_canonical f)

theorem normalize_eq_iff (F G : Hom S U) : normalize F = normalize G ↔ Nonempty (Iso F G) := by
  constructor
  · intro h
    exact ⟨(realizeNormalize F).trans ((h ▸ realizeNormalize G).symm)⟩
  · rintro ⟨e⟩
    exact ((Iso.refl S.skeletonHom).comp e).operationMap

def homSetoid (S : Theory.{u,v}) (U : Theory.{u',v'}) : Setoid (Hom S U) where
  r F G := Nonempty (Iso F G)
  iseqv := ⟨fun F => ⟨Iso.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

/-- This comparison allows independent object and morphism universes on both sides. -/
def homEquiv : Quotient (homSetoid S U) ≃ S.operations.Map U.operations where
  toFun := Quotient.lift normalize (fun _ _ h => (normalize_eq_iff _ _).mpr h)
  invFun f := Quotient.mk _ (realize f)
  left_inv := by
    intro F
    induction F using Quotient.inductionOn with
    | h F => exact Quotient.sound ⟨(realizeNormalize F).symm⟩
  right_inv := normalize_realize

@[simp] theorem normalize_id (S : Theory.{u,v}) : normalize (Hom.id S) = Operations.Map.id S.operations := by
  change Operations.operationMap (Hom.comp S.skeletonHom (Hom.id S)) = _
  rw [Hom.comp_id]
  have hi : (Operations.Map.id S.operations).theoryHom = Hom.id S.operations.theory := by rfl
  simpa only [hi, Hom.id_comp] using Operations.operationMap_canonical (Operations.Map.id S.operations)

@[simp] theorem normalize_comp {V : Theory.{u'',v''}} (F : Hom S U) (G : Hom U V) :
    normalize (Hom.comp F G) = (normalize F).comp (normalize G) := by
  have h := (normalization (Hom.comp S.skeletonHom F)).comp (Iso.refl G)
  have he := h.operationMap
  dsimp only [canonical] at he
  rw [Hom.comp_assoc, Hom.comp_assoc] at he
  exact he.trans (operationMap_precomp (normalize F) (Hom.comp U.skeletonHom G))
/-- The existing restriction/recovery API uses this same normalized operation map. -/
theorem normalize_eq_operations {A B : Theory.{u,v}} (F : Hom A B) :
    normalize F = F.operations := rfl
end ArbitrarySource

/-- Same theory objects, with generator-respecting isomorphism classes of interpretations. -/
structure QuotientTheory where
  theory : Theory.{u,v}

namespace QuotientTheory
instance : Category QuotientTheory.{u,v} where
  Hom S U := Quotient (homSetoid S.theory U.theory)
  id S := Quotient.mk _ (Hom.id S.theory)
  comp := Quotient.map₂ Hom.comp (fun _ _ h _ _ k => by
    obtain ⟨e⟩ := h
    obtain ⟨d⟩ := k
    exact ⟨e.comp d⟩)
  id_comp := by
    intro S U F
    induction F using Quotient.inductionOn with
    | h F => exact congrArg (Quotient.mk _) (Hom.id_comp F)
  comp_id := by
    intro S U F
    induction F using Quotient.inductionOn with
    | h F => exact congrArg (Quotient.mk _) (Hom.comp_id F)
  assoc := by
    intro S U V W F G H
    induction F using Quotient.inductionOn with
    | h F =>
      induction G using Quotient.inductionOn with
      | h G =>
        induction H using Quotient.inductionOn with
        | h H => exact congrArg (Quotient.mk _) (Hom.comp_assoc F G H)

/-- Projection retains the actual interpretations and composes their classes. -/
def projection : Theory.{u,v} ⥤ QuotientTheory.{u,v} where
  obj T := ⟨T⟩
  map F := Quotient.mk _ F

/-- Normalization of the quotient category is faithful and full on all theory objects. -/
def operationsFunctor : QuotientTheory.{u,v} ⥤ Operations.{v} where
  obj T := T.theory.operations
  map F := homEquiv F
  map_id T := normalize_id T.theory
  map_comp F G := by
    induction F using Quotient.inductionOn with
    | h F =>
      induction G using Quotient.inductionOn with
      | h G => exact normalize_comp F G

def operationsFullyFaithful : operationsFunctor.{u,v}.FullyFaithful where
  preimage f := homEquiv.symm f
  map_preimage f := homEquiv.apply_symm_apply f
  preimage_map f := homEquiv.symm_apply_apply f

theorem projection_eq_iff {S U : Theory.{u,v}} (F G : Hom S U) :
    projection.map F = projection.map G ↔ Nonempty (Iso F G) := Quotient.eq

theorem projection_normalization {S U : Theory.{u,v}} (F : Hom S U) :
    operationsFunctor.map (projection.map F) = normalize F := rfl
end QuotientTheory
end SquareKit.Lawvere.CoherentComparison

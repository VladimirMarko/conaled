import SquareKit.Lawvere.MonadComparison
import SquareKit.Lawvere.CoherentComparison
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.Type

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Filtered colimits of Lawvere models, and finitarity of equational monads. -/
noncomputable section
namespace SquareKit.Lawvere
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace Model
variable {T : Theory.{v,w}}

def inclusion : Model T (Type u) ⥤ (T.Obj ⥤ Type u) where
  obj M := M.toFunctor
  map f := f

def carrier : Model T (Type u) ⥤ Type u :=
  inclusion ⋙ (evaluation T.Obj (Type u)).obj T.generator

variable {J : Type u} [Category.{u} J] [IsFiltered J] (D : J ⥤ Model T (Type u))

instance flip_preservesFiniteProducts : PreservesFiniteProducts (D ⋙ inclusion).flip where
  preserves n := preservesLimitsOfShape_of_evaluation _ (Discrete (Fin n)) (fun j => by
    change PreservesLimitsOfShape (Discrete (Fin n)) (D.obj j).toFunctor
    infer_instance)

def filteredColimit : Model T (Type u) :=
  ⟨(D ⋙ inclusion).flip ⋙ colim, inferInstance⟩

def filteredCocone : Cocone D where
  pt := filteredColimit D
  ι :=
    { app j := (pointwiseCocone (D ⋙ inclusion)).ι.app j
      naturality _i _j f := (pointwiseCocone (D ⋙ inclusion)).ι.naturality f }

def filteredIsColimit : IsColimit (filteredCocone D) where
  desc s := (pointwiseIsColimit (D ⋙ inclusion)).desc (inclusion.mapCocone s)
  fac s j := (pointwiseIsColimit (D ⋙ inclusion)).fac (inclusion.mapCocone s) j
  uniq s m h := (pointwiseIsColimit (D ⋙ inclusion)).uniq (inclusion.mapCocone s) m h

instance : HasColimit D := ⟨_, filteredIsColimit D⟩

instance : PreservesColimit D (inclusion (T := T)) :=
  preservesColimit_of_preserves_colimit_cocone (filteredIsColimit D)
    (pointwiseIsColimit (D ⋙ inclusion))

instance : PreservesColimitsOfShape J (inclusion.{u,v,w} (T := T)) where
  preservesColimit := inferInstance

instance : PreservesFilteredColimitsOfSize.{u,u} (inclusion.{u,v,w} (T := T)) where
  preserves_filtered_colimits _ := inferInstance

instance : PreservesFilteredColimitsOfSize.{u,u} (carrier.{u,v,w} (T := T)) :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{u,u}
    (inclusion ⋙ (evaluation T.Obj (Type u)).obj T.generator))

end Model

namespace Presentation
variable (P : Presentation.{u})

def equationForget : P.EquationModel.{u,u} ⥤ Type u where
  obj A := A.Carrier
  map h := TypeCat.ofHom h.toFun

def equationCarrierIso : P.equationForget ≅
    P.equationModelEquivalence.functor ⋙ Model.carrier :=
  NatIso.ofComponents (fun A => show A.Carrier ≅ (Fin 1 → A.Carrier) from
    { hom := TypeCat.ofHom (fun x _ => x)
      inv := TypeCat.ofHom (fun f : Fin 1 → A.Carrier => f 0)
      hom_inv_id := rfl
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro f
        funext i
        exact congrArg f (Fin.eq_zero i).symm })
    (by intro A B h; rfl)

instance : PreservesFilteredColimitsOfSize.{u,u} P.equationForget where
  preserves_filtered_colimits _J _ _ :=
    preservesColimitsOfShape_of_natIso P.equationCarrierIso.symm

def freeEquations : Type u ⥤ P.EquationModel.{u,u} :=
  P.monad.free ⋙ P.equationMonadEquivalence.inverse

def freeEquationsAdjunction : P.freeEquations ⊣ P.equationForget :=
  P.monad.adj.comp P.equationMonadEquivalence.symm.toAdjunction

instance : PreservesColimitsOfSize.{u,u} P.freeEquations :=
  P.freeEquationsAdjunction.leftAdjoint_preservesColimits

def freeUnderlyingIso : P.freeEquations ⋙ P.equationForget ≅ P.monad.toFunctor :=
  NatIso.ofComponents (fun X => P.monad.forget.mapIso
    (P.equationMonadEquivalence.counitIso.app (P.monad.free.obj X)))
    (by
      intro X Y f
      exact congrArg CategoryTheory.Monad.Algebra.Hom.f
        (P.equationMonadEquivalence.counitIso.hom.naturality (P.monad.free.map f)))

/-- Finite-arity equations give a genuinely finitary monad: preservation is derived. -/
instance : PreservesFilteredColimitsOfSize.{u,u} P.monad.toFunctor where
  preserves_filtered_colimits _J _ _ :=
    preservesColimitsOfShape_of_natIso P.freeUnderlyingIso

end Presentation
end SquareKit.Lawvere


namespace SquareKit.Lawvere.TypeMonad
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
universe u

/-- Finite sets detect isomorphisms between finitary endofunctors on this universe. -/
theorem isIso_of_finite {F G : Type u ⥤ Type u}
    [PreservesFilteredColimitsOfSize.{u,u} F]
    [PreservesFilteredColimitsOfSize.{u,u} G]
    (α : F ⟶ G) (h : ∀ (X : Type u) [Finite X], IsIso (α.app X)) : IsIso α := by
  have : PreservesFilteredColimitsOfSize.{0,u} F :=
    preservesFilteredColimitsOfSize_shrink F
  have : PreservesFilteredColimitsOfSize.{0,u} G :=
    preservesFilteredColimitsOfSize_shrink G
  have hx (X : Type u) : IsIso (α.app X) := by
    have : IsFiltered (HasCardinalLT.Set X Cardinal.aleph0) :=
      HasCardinalLT.Set.isFiltered_of_aleph0_le X Cardinal.aleph0 le_rfl
    let D := HasCardinalLT.Set.functor X Cardinal.aleph0
    have : PreservesColimitsOfShape (HasCardinalLT.Set X Cardinal.aleph0) F := inferInstance
    have : PreservesColimitsOfShape (HasCardinalLT.Set X Cardinal.aleph0) G := inferInstance
    have (A : HasCardinalLT.Set X Cardinal.aleph0) : Finite (D.obj A) :=
      (hasCardinalLT_aleph0_iff A.val).mp A.prop
    have (A : HasCardinalLT.Set X Cardinal.aleph0) : IsIso ((whiskerLeft D α).app A) :=
      h (D.obj A)
    have : IsIso (whiskerLeft D α) := NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit D α
      (HasCardinalLT.Set.cocone X Cardinal.aleph0)
      (HasCardinalLT.Set.isColimitCocone X Cardinal.aleph0 le_rfl)
  exact NatIso.isIso_of_isIso_app _

end SquareKit.Lawvere.TypeMonad


namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u
variable (T : CategoryTheory.Monad (Type u))

instance evaluation_isIso_finite (X : Type u) [Finite X] : IsIso ((evaluation T).app X) := by
  let := Fintype.ofFinite X
  let e : X ≅ ULift.{u} (Fin (Fintype.card X)) :=
    ((Fintype.equivFin X).trans Equiv.ulift.symm).toIso
  have : IsIso ((evaluation T).app (ULift.{u} (Fin (Fintype.card X)))) := by
    apply (isIso_iff_bijective _).mpr
    change Function.Bijective (evaluate T)
    have h : (evaluate T : _ → T.obj (ULift.{u} (Fin (Fintype.card X)))) =
      (operations T).freeMonadOperationsEquiv (Fintype.card X) := funext (evaluate_finite T)
    rw [h]
    exact Equiv.bijective _
  have h : (evaluation T).app X =
      (operations T).freeMonad.map e.hom ≫ (evaluation T).app _ ≫ T.map e.inv := by
    rw [(evaluation T).naturality_assoc, ← T.map_comp, e.hom_inv_id, T.map_id,
      Category.comp_id]
  rw [h]
  infer_instance

/-- The free finite-operation presentation recovers every finitary native monad. -/
def recoveryIso [PreservesFilteredColimitsOfSize.{u,u} T.toFunctor] :
    (operations T).freeMonad ≅ T := by
  have : PreservesFilteredColimitsOfSize.{u,u} (operations T).freeMonad.toFunctor :=
    inferInstanceAs (PreservesFilteredColimitsOfSize.{u,u} (operations T).canonicalPresentation.monad.toFunctor)
  have : IsIso (evaluation T).toNatTrans :=
    isIso_of_finite _ (fun X _ => evaluation_isIso_finite T X)
  exact MonadIso.mk (asIso (evaluation T).toNatTrans) (evaluation T).app_η (evaluation T).app_μ

end
end SquareKit.Lawvere.TypeMonad


namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u

theorem natTrans_ext_finite {F G : Type u ⥤ Type u}
    [PreservesFilteredColimitsOfSize.{u,u} F]
    (α β : F ⟶ G) (h : ∀ (X : Type u) [Finite X], α.app X = β.app X) : α = β := by
  have : PreservesFilteredColimitsOfSize.{0,u} F := preservesFilteredColimitsOfSize_shrink F
  apply NatTrans.ext
  funext X
  have : IsFiltered (HasCardinalLT.Set X Cardinal.aleph0) :=
    HasCardinalLT.Set.isFiltered_of_aleph0_le X Cardinal.aleph0 le_rfl
  let D := HasCardinalLT.Set.functor X Cardinal.aleph0
  let hc := isColimitOfPreserves F (HasCardinalLT.Set.isColimitCocone X Cardinal.aleph0 le_rfl)
  apply hc.hom_ext
  intro A
  have : Finite (D.obj A) := (hasCardinalLT_aleph0_iff A.val).mp A.prop
  change F.map _ ≫ α.app X = F.map _ ≫ β.app X
  rw [α.naturality, β.naturality, h (D.obj A)]

theorem natTrans_ext_arities {F G : Type u ⥤ Type u}
    [PreservesFilteredColimitsOfSize.{u,u} F]
    (α β : F ⟶ G) (h : ∀ n, α.app (ULift.{u} (Fin n)) = β.app (ULift.{u} (Fin n))) : α = β := by
  apply natTrans_ext_finite α β
  intro X _
  let := Fintype.ofFinite X
  let e : X ≅ ULift.{u} (Fin (Fintype.card X)) :=
    ((Fintype.equivFin X).trans Equiv.ulift.symm).toIso
  apply (cancel_mono (G.map e.hom)).mp
  rw [← α.naturality, ← β.naturality, h]

theorem monadHom_ext_operations {T U : CategoryTheory.Monad (Type u)}
    [PreservesFilteredColimitsOfSize.{u,u} T.toFunctor]
    (f g : T ⟶ U) (h : operationsMap f = operationsMap g) : f = g := by
  apply MonadHom.ext
  exact congrArg NatTrans.app (natTrans_ext_arities _ _ (fun n => ConcreteCategory.hom_ext _ _
    (fun t => congrArg (fun φ : (operations T).Map (operations U) => φ.map t) h)))

end
end SquareKit.Lawvere.TypeMonad


namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u
variable {T U : CategoryTheory.Monad (Type u)}
  [PreservesFilteredColimitsOfSize.{u,u} T.toFunctor]

def homOfOperations (φ : (operations T).Map (operations U)) : T ⟶ U :=
  (recoveryIso T).inv ≫ φ.toMonadHom

@[simp] theorem operationsMap_homOfOperations (φ : (operations T).Map (operations U)) :
    operationsMap (homOfOperations φ) = φ := by
  apply Operations.Map.ext
  intro n t
  change φ.evaluate ((recoveryIso T).inv.app (ULift.{u} (Fin n)) t) = φ.map t
  rw [φ.evaluate_finite, ← evaluate_finite T]
  congr 1
  exact ConcreteCategory.congr_hom
    (congrArg (fun h : T ⟶ T => h.app (ULift.{u} (Fin n))) (recoveryIso T).inv_hom_id) t

@[simp] theorem homOfOperations_operationsMap (f : T ⟶ U) :
    homOfOperations (operationsMap f) = f :=
  monadHom_ext_operations _ _ (operationsMap_homOfOperations _)

/-- All morphisms are recovered, not just the monads themselves. -/
def homEquiv : (T ⟶ U) ≃ (operations T).Map (operations U) where
  toFun := operationsMap
  invFun := homOfOperations
  left_inv := homOfOperations_operationsMap
  right_inv := operationsMap_homOfOperations

end
end SquareKit.Lawvere.TypeMonad

namespace SquareKit.Lawvere
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u


/-- Native monads and native monad morphisms, with derived filtered-colimit preservation. -/
structure FinitaryMonad where
  monad : CategoryTheory.Monad (Type u)
  preserves : PreservesFilteredColimitsOfSize.{u,u} monad.toFunctor

attribute [instance] FinitaryMonad.preserves

namespace FinitaryMonad
instance : Category FinitaryMonad.{u} where
  Hom T U := T.monad ⟶ U.monad
  id T := 𝟙 T.monad
  comp f g := f ≫ g

def operationsFunctor : FinitaryMonad.{u} ⥤ Operations.{u} where
  obj T := TypeMonad.operations T.monad
  map := TypeMonad.operationsMap
  map_id _ := by apply Operations.Map.ext; intros; rfl
  map_comp _ _ := by apply Operations.Map.ext; intros; rfl

def fullyFaithful : operationsFunctor.{u}.FullyFaithful where
  preimage := TypeMonad.homOfOperations
  map_preimage := TypeMonad.operationsMap_homOfOperations
  preimage_map := TypeMonad.homOfOperations_operationsMap

instance : operationsFunctor.{u}.Full := fullyFaithful.full
instance : operationsFunctor.{u}.Faithful := fullyFaithful.faithful

def ofOperations (O : Operations.{u}) : FinitaryMonad.{u} :=
  ⟨O.freeMonad, inferInstanceAs
    (PreservesFilteredColimitsOfSize.{u,u} O.canonicalPresentation.monad.toFunctor)⟩

def operationsIso (O : Operations.{u}) : operationsFunctor.obj (ofOperations O) ≅ O where
  hom := O.freeMonadRecovery
  inv := O.freeMonadRecoveryInverse
  hom_inv_id := by
    apply Operations.Map.ext
    intro n t
    exact (Equiv.ofBijective (@O.freeMonadRecovery.map n)
      (O.freeMonadOperationsEquiv n).bijective).symm_apply_apply t
  inv_hom_id := by
    apply Operations.Map.ext
    intro n t
    exact (Equiv.ofBijective (@O.freeMonadRecovery.map n)
      (O.freeMonadOperationsEquiv n).bijective).apply_symm_apply t

instance : operationsFunctor.{u}.EssSurj where
  mem_essImage O := ⟨ofOperations O, ⟨operationsIso O⟩⟩

instance : operationsFunctor.{u}.IsEquivalence where

/-- The strict finite-operation category is equivalent to all finitary monads on Type u. -/
def operationsEquivalence : FinitaryMonad.{u} ≌ Operations.{u} := operationsFunctor.asEquivalence

end FinitaryMonad
end
end SquareKit.Lawvere


namespace SquareKit.Lawvere.TypeMonad
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u
variable (T : CategoryTheory.Monad (Type u))
  [PreservesFilteredColimitsOfSize.{u,u} T.toFunctor]

/-- Models of the finite-operation theory are all native Eilenberg-Moore algebras. -/
def modelAlgebraEquivalence : Model (operations T).theory (Type u) ≌ T.Algebra :=
  (operations T).modelMonadEquivalence.trans (Monad.algebraEquivOfIsoMonads (recoveryIso T))

end
end SquareKit.Lawvere.TypeMonad

namespace SquareKit.Lawvere.FinitaryMonad
noncomputable section
open CategoryTheory
universe u

/-- The reverse functor uses the canonical free monad on objects. -/
def freeFunctor : Operations.{u} ⥤ FinitaryMonad.{u} where
  obj := ofOperations
  map {O R} φ := operationsFunctor.preimage ((operationsIso O).hom ≫ φ ≫ (operationsIso R).inv)
  map_id O := by
    apply operationsFunctor.map_injective
    simp only [Functor.map_preimage, Category.id_comp, Iso.hom_inv_id]
    exact (operationsFunctor.map_id _).symm
  map_comp {O R S} φ ψ := by
    apply operationsFunctor.map_injective
    simp only [Functor.map_preimage, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

def freeOperationsIso : freeFunctor ⋙ operationsFunctor ≅ 𝟭 Operations.{u} :=
  NatIso.ofComponents operationsIso (by
    intro O R φ
    change operationsFunctor.map (operationsFunctor.preimage _) ≫ _ = _
    simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

end
end SquareKit.Lawvere.FinitaryMonad


namespace SquareKit.Lawvere.FinitaryMonad
noncomputable section
open CategoryTheory
universe u

def freeMonadIso : operationsFunctor ⋙ freeFunctor ≅ 𝟭 FinitaryMonad.{u} :=
  NatIso.ofComponents (fun T => fullyFaithful.preimageIso (operationsIso (operationsFunctor.obj T))) (by
    intro T U f
    apply operationsFunctor.map_injective
    simp only [Functor.comp_obj, Functor.id_obj, Functor.map_comp,
      Functor.FullyFaithful.preimageIso_hom, fullyFaithful.map_preimage]
    change operationsFunctor.map (operationsFunctor.preimage _) ≫ _ = _
    simp only [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.id_map])

/-- Both directions retain the explicit canonical free construction. -/
def canonicalEquivalence : Operations.{u} ≌ FinitaryMonad.{u} :=
  CategoryTheory.Equivalence.mk freeFunctor operationsFunctor freeOperationsIso.symm freeMonadIso

end
end SquareKit.Lawvere.FinitaryMonad


namespace SquareKit.Lawvere.CoherentComparison.QuotientTheory
noncomputable section
open CategoryTheory
universe u v

/-- The original theory API acts on native finitary monads through coherent normalization. -/
def monadFunctor : QuotientTheory.{u,v} ⥤ FinitaryMonad.{v} :=
  operationsFunctor ⋙ FinitaryMonad.freeFunctor

def monadFullyFaithful : monadFunctor.{u,v}.FullyFaithful :=
  operationsFullyFaithful.comp FinitaryMonad.canonicalEquivalence.fullyFaithfulFunctor

end
end SquareKit.Lawvere.CoherentComparison.QuotientTheory

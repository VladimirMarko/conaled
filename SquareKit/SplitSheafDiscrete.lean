import SquareKit.SplitFunctionMap
import SquareKit.SplitSheafCategory
import SquareKit.SplitSheafDisjointSum
import SquareKit.SplitSheafDecidableEquality

/-! The actual equality-or-negation coproduct and its uniform comparison with
logical equality decisions. This is decidable equality, not a cohesion modality.
The identities here belong to the selected Type-valued sheaf model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}
def negationType (E : Ty Γ) : Ty Γ := SplitSheafPi.pi E (tySub (falseType Γ) (p E))
theorem negationType_proposition (E : Ty Γ) : IsProposition (negationType E) :=
  pi_proposition E _ (proposition_sub _ falseType_proposition _)
theorem negationType_disjoint (E : Ty Γ) (c : Γ.obj.Elements)
    (e : E.family.obj c) (n : (negationType E).family.obj c) :
    (SheafPredicate.bottom Γ).obj c.obj c.val :=
  (SplitFunctionDiagram.evaluate E.family (tySub (falseType Γ) (p E)).family c n e).down.down

def decisionIso (E : Ty Γ) (hE : IsProposition E) :
    sumObject E (negationType E) ≅ extension (localOr E (negationType E)) :=
  sumLocalOrIso E (negationType E) hE (negationType_proposition E) (negationType_disjoint E)

def equalityDecisionIso (A : Ty Γ) (x y : Tm A) :
    sumObject (identityType A x y) (negationType (identityType A x y)) ≅
      extension (localOr (identityType A x y) (negationType (identityType A x y))) :=
  decisionIso (identityType A x y) (identityType_proposition A x y)
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}
def decisionFamily (E : Ty Γ) : Ty Γ := ofDisplay (sumProjection E (negationType E))

def decisionFamilyIso (E : Ty Γ) (hE : IsProposition E) :
    (decisionFamily E).family ≅ (localOr E (negationType E)).family :=
  let d : Over.mk (sumProjection E (negationType E)) ≅ Over.mk (p (localOr E (negationType E))) :=
    Over.isoMk (decisionIso E hE) (sumToLogical_projection E (negationType E))
  let e := ((fromOver (X := Γ)).mapIso d).trans
      (familyRecoveryIso.app (localOr E (negationType E)))
  { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }

end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}

def logicalDiscreteType (A : Ty Γ) : Ty Γ :=
  SplitSheafPi.pi A (SplitSheafPi.pi (duplicate A)
    (localOr (duplicateBody A) (negationType (duplicateBody A))))
def discreteType (A : Ty Γ) : Ty Γ :=
  SplitSheafPi.pi A (SplitSheafPi.pi (duplicate A) (decisionFamily (duplicateBody A)))

def discreteComparison (A : Ty Γ) : (discreteType A).family ≅ (logicalDiscreteType A).family :=
  SplitFunctionDiagram.piIso A.family
    (SplitFunctionDiagram.piIso (duplicate A).family
      (decisionFamilyIso (duplicateBody A) (identityType_proposition _ _ _)))

def logicalDiscreteWitness (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) :
    Tm (logicalDiscreteType A) :=
  SplitSheafPi.lam A (SplitSheafPi.lam (duplicate A)
    (equalityDecision (tySub (duplicate A) (p (duplicate A)))
      (SheafDecidableEquality.over_pullback (extension_pullback (duplicate A) (p (duplicate A)))
        (SheafDecidableEquality.over_pullback (extension_pullback A (p A)) hA))
      (tmSub (q A) (p (duplicate A))) (q (duplicate A))))

def discreteWitness (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) : Tm (discreteType A) :=
  (SplitPresheaf.isoTerms (discreteComparison A)).symm (logicalDiscreteWitness A hA)

theorem discreteWitness_comparison (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) :
    SplitPresheaf.mapTerm (discreteComparison A).hom (discreteWitness A hA) = logicalDiscreteWitness A hA := by
  unfold discreteWitness
  change SplitPresheaf.mapTerm (discreteComparison A).hom
    (SplitPresheaf.mapTerm (discreteComparison A).inv _) = _
  rw [SplitPresheaf.mapTerm_comp, Iso.inv_hom_id, SplitPresheaf.mapTerm_id]

end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type (max u v))}

theorem negationType_sub (E : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (negationType E) σ = negationType (tySub E σ) := by
  unfold negationType
  simp only [SplitSheafPi.substitution, falseType_sub]

theorem logicalDiscreteType_sub (A : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (logicalDiscreteType A) σ = logicalDiscreteType (tySub A σ) := by
  unfold logicalDiscreteType
  rw [SplitSheafPi.substitution, SplitSheafPi.substitution, localOr_sub, negationType_sub]
  congr 1

theorem logicalDiscreteType_proposition (A : Ty Γ) : IsProposition (logicalDiscreteType A) :=
  pi_proposition A _ (pi_proposition (duplicate A) _ (localOr_proposition _ _))

theorem discreteType_proposition (A : Ty Γ) : IsProposition (discreteType A) := by
  intro c
  constructor
  intro x y
  have h := ((logicalDiscreteType_proposition A) c).elim
    ((discreteComparison A).hom.app c x) ((discreteComparison A).hom.app c y)
  have hi := congrArg (fun k => k.app c) (discreteComparison A).hom_inv_id
  exact ((congrArg (fun f => f x) hi).symm.trans (congrArg ((discreteComparison A).inv.app c) h)).trans
    (congrArg (fun f => f y) hi)

def discreteReindexIso (A : Ty Γ) (σ : Δ ⟶ Γ) :
    (tySub (discreteType A) σ).family ≅ (discreteType (tySub A σ)).family :=
  (Functor.isoWhiskerLeft σ.hom.mapElements (discreteComparison A)) ≪≫
    eqToIso (congrArg Ty.family (logicalDiscreteType_sub A σ)) ≪≫
    (discreteComparison (tySub A σ)).symm

/-- The uniform family comparison commutes with contextual substitution. -/
theorem discreteComparison_natural (A : Ty Γ) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.hom.mapElements (discreteComparison A).hom ≫
      eqToHom (congrArg Ty.family (logicalDiscreteType_sub A σ)) =
        (discreteReindexIso A σ).hom ≫ (discreteComparison (tySub A σ)).hom := by
  simp [discreteReindexIso, Category.assoc]

/-- The inverse comparison has the same base-change square. -/
theorem discreteComparison_inv_natural (A : Ty Γ) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.hom.mapElements (discreteComparison A).inv ≫
      (discreteReindexIso A σ).hom =
        eqToHom (congrArg Ty.family (logicalDiscreteType_sub A σ)) ≫
          (discreteComparison (tySub A σ)).inv := by
  simp [discreteReindexIso, ← Functor.whiskerLeft_comp, ← Category.assoc]

theorem discreteWitness_natural (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A))
    (σ : Δ ⟶ Γ) :
    SplitPresheaf.mapTerm (discreteReindexIso A σ).hom (tmSub (discreteWitness A hA) σ) =
      discreteWitness (tySub A σ) (SheafDecidableEquality.over_pullback (extension_pullback A σ) hA) :=
  (proposition_terms _ (discreteType_proposition _)).elim _ _
end SquareKit.SplitSheaf

namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ Ξ : Sheaf J (Type (max u v))}

theorem discreteReindex_id (A : Ty Γ) : (discreteReindexIso A (𝟙 Γ)).hom = 𝟙 (discreteType A).family := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact ((discreteType_proposition A) c).elim _ _

theorem discreteReindex_comp (A : Ty Γ) (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) :
    Functor.whiskerLeft τ.hom.mapElements (discreteReindexIso A σ).hom ≫
      (discreteReindexIso (tySub A σ) τ).hom = (discreteReindexIso A (τ ≫ σ)).hom := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact ((discreteType_proposition (tySub A (τ ≫ σ))) c).elim _ _
end SquareKit.SplitSheaf


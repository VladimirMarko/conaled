import SquareKit.Internal.DependentJudgments.Finite.Stability
import SquareKit.SmoothFiniteModel
import SquareKit.Internal.DependentJudgments.SheafLocalLogic
import SquareKit.Internal.DependentJudgments.Finite.Theory
import SquareKit.SplitSheafDecidableEquality

/-! The smooth indexed finite family supplies source equality decisions and boundary rules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothOpenSite
open CategoryTheory SplitSheaf
variable (Γ : Sheaf topology Type)
def finiteZeroFalse : Tm (tySub (falseType Γ) (p (finiteType (numeral (Γ := Γ) 0)))) := by
  rw [falseType_sub]
  apply prove
  intro U x
  exact finiteZero_section_empty ((finiteNumeralIso 0 Γ).hom.hom.app U x).1

theorem finiteOne_proposition : IsProposition (finiteType (numeral (Γ := Γ) 1)) := by
  intro x
  constructor
  intro a b
  let i := finiteNumeralIso 1 Γ
  have hp := finiteNumeralIso_projection 1 Γ
  have hproj (t : (finiteType (numeral (Γ := Γ) 1)).family.obj x) :
      (i.hom.hom.app x.obj ⟨x.val,t⟩).2 = x.val :=
    congrArg (fun k => k.hom.app x.obj ⟨x.val,t⟩) hp
  have he : i.hom.hom.app x.obj ⟨x.val,a⟩ = i.hom.hom.app x.obj ⟨x.val,b⟩ :=
    Prod.ext ((finiteOne_subsingleton x.obj).elim _ _) ((hproj a).trans (hproj b).symm)
  have hi : Function.Injective (i.hom.hom.app x.obj) :=
    (ConcreteCategory.bijective_of_isIso (i.hom.hom.app x.obj)).injective
  have h := hi he
  exact eq_of_heq (Sigma.mk.inj h).2

local instance : Limits.PreservesFiniteLimits (constantSheaf topology Type) := by
  unfold constantSheaf
  infer_instance

def finiteOnePoint : Tm (finiteType (numeral (Γ := Γ) 1)) := by
  let ht := Limits.IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Limits.Types.isTerminalPUnit
  let label : Γ ⟶ finiteOrdinal 1 := ht.from Γ ≫ (constantSheaf topology Type).map (↾fun _ : PUnit => (0 : Fin 1))
  let f : Γ ⟶ extension (finiteType (numeral (Γ := Γ) 1)) :=
    SheafRelation.lift label (𝟙 Γ) ≫ (finiteNumeralIso 1 Γ).inv
  apply readTerm _ (σ := 𝟙 Γ) f
  have h := congrArg (fun k => (finiteNumeralIso 1 Γ).inv ≫ k) (finiteNumeralIso_projection 1 Γ)
  simp only [←Category.assoc,Iso.inv_hom_id,Category.id_comp] at h
  dsimp [f]
  erw [Category.assoc,←h]
  rfl
end SquareKit.SmoothOpenSite
namespace SquareKit.SmoothOpenSite
open CategoryTheory SplitSheaf

def finiteCapability : Internal.DependentJudgments.Finite.Capability finiteModel.toStructuralModel
    (piCapability naturalObject ordinalType) (truncCapability naturalObject ordinalType)
    (localLogicCapability naturalObject ordinalType) where
  numeral Γ n := ⟨numeral (Γ := Γ) n⟩
  zeroFalse Γ := ⟨finiteZeroFalse Γ⟩
  onePoint Γ := ⟨finiteOnePoint Γ⟩
  one_proposition Γ := finiteOne_proposition Γ
  identity_proposition n x y := identityType_proposition (finiteType n.down) x.down y.down
  decide n x y := ⟨equalityDecision (finiteType n.down) (finiteType_decidableOver n.down) x.down y.down⟩
end SquareKit.SmoothOpenSite
namespace SquareKit.SmoothOpenSite
open CategoryTheory SplitSheaf Internal.DependentJudgments

def finiteLogicModel := Finite.model finiteModel (sigmaCapability naturalObject ordinalType)
  (piCapability naturalObject ordinalType) (truncCapability naturalObject ordinalType)
  (predicateCodeCapability naturalObject ordinalType) (propositionCapability naturalObject ordinalType)
  (localLogicCapability naturalObject ordinalType) finiteCapability

end SquareKit.SmoothOpenSite

namespace SquareKit.SmoothOpenSite
open CategoryTheory SplitSheaf Internal.DependentJudgments

def finiteStable : Finite.Stable finiteModel.toStructuralModel
    (piStable naturalObject ordinalType) (truncStable naturalObject ordinalType)
    (localLogicStable naturalObject ordinalType) where
  toCapability := finiteCapability
  numeral_sub n σ := heq_of_eq (congrArg ULift.up (numeral_sub n σ.down))
  onePoint_sub σ := by
    have he : tySub (finiteType (numeral (Γ := _) 1)) σ.down = finiteType (numeral (Γ := _) 1) := by
      rw [finiteType_sub,numeral_sub]
    apply (ulift_transport_heq he _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (finiteOne_proposition _)).elim _ _
  zeroFalse_sub σ := by
    have hf := Finite.numeralFiber_sub finiteModel.toStructuralModel
      (piStable naturalObject ordinalType) (truncStable naturalObject ordinalType)
      (localLogicStable naturalObject ordinalType) finiteCapability 0 σ
      (heq_of_eq (congrArg ULift.up (numeral_sub 0 σ.down)))
    have he := finiteModel.toStructuralModel.reindexComparison_subTy
      (finiteModel.fiber (finiteCapability.numeral _ 0)) (falseType _)
      (finiteModel.fiber (finiteCapability.numeral _ 0)) σ hf
    have hfalse : finiteModel.subTy (finiteModel.subTy (falseType _) (finiteModel.weaken _ (finiteModel.fiber (finiteCapability.numeral _ 0))))
        (finiteModel.reindexComparison _ _ σ hf) =
        finiteModel.subTy (falseType _) (finiteModel.weaken _ (finiteModel.fiber (finiteCapability.numeral _ 0))) := by
      rw [he]
      congr 1
    apply (cast_heq (congrArg (finiteModel.Section _) hfalse) _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (proposition_sub _ falseType_proposition _)).elim _ _
  decide_sub n x y σ n' x' y' hn hx hy := by
    cases eq_of_heq hn
    cases eq_of_heq hx
    cases eq_of_heq hy
    apply (ulift_transport_heq (equalityDecision_type_sub (finiteType n.down) x.down y.down σ.down) _).symm.trans
    apply heq_of_eq
    apply ULift.ext
    exact (proposition_terms _ (localOr_proposition _ _)).elim _ _
end SquareKit.SmoothOpenSite

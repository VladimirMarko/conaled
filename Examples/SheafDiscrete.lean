import SquareKit.SplitSheafDiscrete
import SquareKit.SmoothFiniteModel
import Examples.SmoothFiniteSubobject
import Examples.SheafComprehensionSource

/-! Actual equality decisions at variable bounds, arbitrary proposition subtypes,
empty subtypes and disconnected parameters, with a source-interpretation comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.SheafDiscrete.Finite
open CategoryTheory SquareKit SplitSheaf SmoothOpenSite
def variableBound {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) : Tm (discreteType (finiteType n)) :=
  discreteWitness (finiteType n) (finiteType_decidableOver n)
theorem variableBound_substitution {Γ Δ : Sheaf topology Type} (n : Tm (naturalType Γ)) (σ : Δ ⟶ Γ) :
    SplitPresheaf.mapTerm (discreteReindexIso (finiteType n) σ).hom
      (tmSub (discreteWitness (finiteType n) (finiteType_decidableOver n)) σ) =
      discreteWitness (finiteType (tmSub n σ)) (finiteType_decidableOver (tmSub n σ)) :=
  (proposition_terms _ (discreteType_proposition _)).elim _ _
end Examples.SheafDiscrete.Finite

namespace Examples.SheafDiscrete.Proposition
open CategoryTheory SquareKit SquareKit.SplitSheaf
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}
theorem proposition_decidable (A : Ty Γ) (hA : IsProposition A) :
    SheafDecidableEquality.DecidableOver (p A) := by
  intro U x y h
  apply Subfunctor.le_sheafify J _ U
  exact Or.inl (proposition_projection A hA U h)

def arbitraryPropositionDecision (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    Tm (discreteType (proofType P hP)) :=
  discreteWitness (proofType P hP) (proposition_decidable _ (proofType_proposition P hP))

def emptyDecision : Tm (discreteType (falseType Γ)) :=
  arbitraryPropositionDecision _ SheafPredicate.bottom_closed

example (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    SplitPresheaf.mapTerm (discreteComparison (proofType P hP)).hom (arbitraryPropositionDecision P hP) =
      logicalDiscreteWitness (proofType P hP) (proposition_decidable _ (proofType_proposition P hP)) :=
  discreteWitness_comparison _ _
end Examples.SheafDiscrete.Proposition

namespace Examples.SheafDiscrete.Disconnected
open CategoryTheory SquareKit SquareKit.SplitSheaf SquareKit.SmoothOpenSite SquareKit.SmoothClutching

theorem constant_decidableOver (B Γ : Sheaf topology Type)
    (hB : SheafDecidableEquality.DecidableEquality B) :
    SheafDecidableEquality.DecidableOver (p (constant B Γ)) :=
  SheafDecidableEquality.over_of_labels _ (constantValue B)
    (fun _ _ _ hp hv => Sigma.ext hp (heq_of_eq hv)) hB

abbrev labelFamily (G : Type) [Group G] := constant (locallyConstantGroupSheaf G) puncturedSheaf
abbrev leftLabel (G : Type) [Group G] (c : G) : Tm (labelFamily G) :=
  constantTerm _ (transition G c)
abbrev rightLabel (G : Type) [Group G] : Tm (labelFamily G) :=
  constantTerm _ (constantSection puncturedSheaf (1 : G))

def actualDecision (G : Type) [Group G] [DecidableEq G] (c : G) :
    Tm (decisionFamily (identityType (labelFamily G) (leftLabel G c) (rightLabel G))) :=
  SplitPresheaf.mapTerm (decisionFamilyIso _ (identityType_proposition _ _ _)).inv
    (equalityDecision (labelFamily G)
      (constant_decidableOver _ _ (SmoothFiniteSubobject.group_labels_decidable G))
      (leftLabel G c) (rightLabel G))

theorem not_everywhere_negative (G : Type) [Group G] (c : G) :
    SheafDecidableEquality.different (transition G c) (constantSection puncturedSheaf (1 : G)) ≠ ⊤ :=
  SmoothFiniteSubobject.disconnected_not_everywhere_different G c
end Examples.SheafDiscrete.Disconnected

namespace Examples.SheafDiscrete.Disconnected
open CategoryTheory Opposite SquareKit SquareKit.SplitSheaf SquareKit.SmoothOpenSite SquareKit.SmoothClutching

theorem not_everywhere_positive (G : Type) [Group G] (c : G) (hc : c ≠ 1) :
    SheafDecidableEquality.equalizer (transition G c) (constantSection puncturedSheaf (1 : G)) ≠ ⊤ := by
  intro h
  apply transition_not_constant G c hc 1
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  have he : (SheafDecidableEquality.equalizer (transition G c)
    (constantSection puncturedSheaf (1 : G))).obj U x := by rw [h]; trivial
  exact he

end Examples.SheafDiscrete.Disconnected

namespace Examples.SheafDiscrete.Disconnected
open CategoryTheory SquareKit SquareKit.SplitSheaf SquareKit.SmoothOpenSite SquareKit.SmoothClutching
theorem actualDecision_comparison (G : Type) [Group G] [DecidableEq G] (c : G) :
    SplitPresheaf.mapTerm (decisionFamilyIso _ (identityType_proposition (labelFamily G) (leftLabel G c) (rightLabel G))).hom
      (actualDecision G c) =
      equalityDecision (labelFamily G)
        (constant_decidableOver _ _ (SmoothFiniteSubobject.group_labels_decidable G))
        (leftLabel G c) (rightLabel G) := by
  unfold actualDecision
  rw [SplitPresheaf.mapTerm_comp, Iso.inv_hom_id, SplitPresheaf.mapTerm_id]
end Examples.SheafDiscrete.Disconnected

namespace Examples.SheafDiscrete.Disconnected
open CategoryTheory SquareKit SquareKit.SplitSheaf SquareKit.SmoothOpenSite SquareKit.SmoothClutching

theorem local_decision_without_uniform_branch (G : Type) [Group G] [DecidableEq G] (c : G) (hc : c ≠ 1) :
    Nonempty (Tm (decisionFamily (identityType (labelFamily G) (leftLabel G c) (rightLabel G)))) ∧
    SheafDecidableEquality.equalizer (transition G c) (constantSection puncturedSheaf (1 : G)) ≠ ⊤ ∧
    SheafDecidableEquality.different (transition G c) (constantSection puncturedSheaf (1 : G)) ≠ ⊤ :=
  ⟨⟨actualDecision G c⟩, not_everywhere_positive G c hc, not_everywhere_negative G c⟩

theorem two_label_control :
    Nonempty (Tm (decisionFamily (identityType (labelFamily (Equiv.Perm Bool))
      (leftLabel (Equiv.Perm Bool) (Equiv.swap false true)) (rightLabel (Equiv.Perm Bool))))) ∧
    SheafDecidableEquality.equalizer (transition (Equiv.Perm Bool) (Equiv.swap false true))
      (constantSection puncturedSheaf (1 : Equiv.Perm Bool)) ≠ ⊤ ∧
    SheafDecidableEquality.different (transition (Equiv.Perm Bool) (Equiv.swap false true))
      (constantSection puncturedSheaf (1 : Equiv.Perm Bool)) ≠ ⊤ := by
  apply local_decision_without_uniform_branch
  intro h
  have he := congrArg (fun p : Equiv.Perm Bool => p false) h
  simp at he
end Examples.SheafDiscrete.Disconnected

namespace Examples.SheafDiscrete.Source
open CategoryTheory SquareKit SplitSheaf SmoothOpenSite Internal.DependentJudgments

def actualDecision {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) (x y : Tm (finiteType n)) :
    Tm (decisionFamily (identityType (finiteType n) x y)) :=
  SplitPresheaf.mapTerm (decisionFamilyIso _ (identityType_proposition _ _ _)).inv
    (equalityDecision (finiteType n) (finiteType_decidableOver n) x y)

theorem actualDecision_logical {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) (x y : Tm (finiteType n)) :
    SplitPresheaf.mapTerm (decisionFamilyIso _ (identityType_proposition (finiteType n) x y)).hom (actualDecision n x y) =
      equalityDecision (finiteType n) (finiteType_decidableOver n) x y := by
  unfold actualDecision
  rw [SplitPresheaf.mapTerm_comp, Iso.inv_hom_id, SplitPresheaf.mapTerm_id]

theorem source_decision_comparison {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) (x y : Tm (finiteType n)) :
    (Finite.Syntax.decide (.var 1) (.var 2) (.var 3)).eval finiteLogicModel.toAlgebra
      ![.context Γ,.term Γ (naturalType Γ) ⟨n⟩,.term Γ (finiteType n) ⟨x⟩,.term Γ (finiteType n) ⟨y⟩] =
      .term Γ (localOr (identityType (finiteType n) x y) (negationType (identityType (finiteType n) x y)))
        ⟨SplitPresheaf.mapTerm (decisionFamilyIso _ (identityType_proposition (finiteType n) x y)).hom (actualDecision n x y)⟩ := by
  rw [actualDecision_logical]
  simp [Finite.Syntax.decide, GuardedTheory.Term.eval, GuardedTheory.Term.app,
    finiteLogicModel, Finite.model, Finite.algebra, Finite.operation, finiteCapability,
    finiteModel, SplitSheaf.model, SplitSheaf.structuralModel, Finite.decisionType,
    piCapability, localLogicCapability, negationType, finiteType, naturalType]
end Examples.SheafDiscrete.Source

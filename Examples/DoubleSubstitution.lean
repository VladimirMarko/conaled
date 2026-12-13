import Examples.DependentPairSharedClient
import SquareKit.DependentDoubleSubstitution

/-! Test the extended rules against the dependent pair compiler and a new axiom. -/
namespace SquareKit.DoubleSubstitutionClient
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient DependentPairComputedTyping
open DependentPairSharedTyping DependentPairSharedClient
open DependentPairSharedFragment (sigmaIndex tauIndex)
open DoubleSubstitution (embed twice eliminate eliminate_twice eliminate_embed)

abbrev start := sourceJudgment (.second (.var m))

def abbreviated :=
  twice (j := start) (R := projectionRules) (H := fun _ => Empty)
    (embed (secondTyped (.var m))) Γn successorSub successorSubTyped Γn tauRaw tauTyped

def recovered :=
  eliminate (TypedSubstitution.fullProjectionLocal false _) (fun _ h => Empty.elim h) abbreviated

set_option backward.isDefEq.respectTransparency false in
theorem recover_selected_tree : recovered = secondTwice (.var m) := by
  unfold recovered abbreviated
  rw [eliminate_twice, eliminate_embed]
  rfl

abbrev extended := DoubleSubstitution.rules projectionRules
abbrev step : extended.Label := .twice start Γn successorSub Γn tauRaw
abbrev Hole (j : Judgment projectionSignature) := {i : extended.Arity step // extended.premise step i = j}

/-- Leave every premise open. In particular the two occurrences of the
same context judgment can be filled independently. -/
def template : DoubleSubstitution.Proof projectionRules Hole (extended.conclusion step) :=
  .rule (R := extended) step (fun i => .hyp ⟨i, rfl⟩)

def supply (i : extended.Arity step) : Proof (extended.premise step i) :=
  match i with
  | .inl (.inl _) => secondTyped (.var m)
  | .inl (.inr (.inl _)) => successorSubTyped.context
  | .inl (.inr (.inr v)) => successorSubTyped.component v
  | .inr (.inl _) => tauTyped.context
  | .inr (.inr v) => tauTyped.component v

def fill (j) (h : Hole j) : DoubleSubstitution.Proof projectionRules (fun _ => Empty) j :=
  embed (h.property ▸ supply h.val)

theorem filled :
    Administrative.erase (TypedSubstitution.fullProjectionLocal false _) (fun _ h => Empty.elim h)
      ((DoubleSubstitution.expand template).graft (fun i h => DoubleSubstitution.expand (fill i h))) =
      secondTwice (.var m) := by
  refine (DoubleSubstitution.eliminate_graft _ _ template fill).symm.trans ?_
  have he : template.graft fill = abbreviated := by
    unfold template abbreviated twice
    rw [DependentBranchTheoryMaps.Derivation.graft]
    congr 1
    funext i
    rcases i with ((_ | (_ | v)) | (_ | v)) <;> rfl
  rw [he]
  exact recover_selected_tree

set_option backward.isDefEq.respectTransparency false in
/-- Compare native proof trees before alignment with the bounded executable
fragment. The executable observation is the entire selected packet. -/
theorem selected (ρ : SingleV → Nat) :
    compile recovered = compiledTwice (.var m) ∧
    projectionToElimination.act (Expr.subst tauRaw (Expr.subst successorSub (secondRaw (.var m)))) =
      targetCode.targetQuote ∧
    targetCode.run ρ = initialCode.run (fun v => (sigmaIndex v).meaning
      (fun w => (tauIndex w).meaning ρ)) := by
  refine ⟨congrArg compile recover_selected_tree, ?_, ?_⟩
  · rw [projectionToElimination.substitution, projectionToElimination.substitution]
    exact substituted_target_quote
  · change (((DependentPairSharedFragment.compileCode finalProof).pass .extended).pass .target).run ρ = _
    rw [DependentPairSharedFragment.Code.pass_run, DependentPairSharedFragment.Code.pass_run,
      ← substitutions_compute_code]
    unfold substitutedCode
    rw [DependentPairSharedFragment.Code.substitute_run, DependentPairSharedFragment.Code.substitute_run]

example : targetCode.run environment = answer ∧ targetCode.run environment ≠ wrongAnswer :=
  ⟨target_execution, execution_rejects_wrong_selection⟩

/-- In this presentation a variable by itself cannot form a type. -/
def formed (i : Judgment projectionSignature) : Prop :=
  match i.form with
  | .type (.var _) => False
  | _ => True

theorem old_formation {i} (d : Proof i) : formed i := by
  induction d with
  | hyp h => exact h.elim
  | rule r ds ih =>
    rcases r with r | (r | (r | (r | r)))
    · cases r <;> try trivial
      case weaken Γ A φ =>
        cases φ <;> try trivial
        case type e =>
          cases e
          · exact ih ⟨2, by change 2 < 3; decide⟩
          · trivial
    · cases r <;> trivial
    · cases r <;> trivial
    · cases r <;> trivial
    · cases r <;> trivial

def newAxiom := Judgment.type Γn (.var m)

inductive Added : Judgment projectionSignature → Type where
  | axiomProof : Added newAxiom

theorem no_discharge :
    ¬ (∀ i, DoubleSubstitution.Proof projectionRules Added i → Nonempty (Proof i)) := by
  intro discharge
  obtain ⟨d⟩ := discharge newAxiom (.hyp .axiomProof)
  exact old_formation d

end SquareKit.DoubleSubstitutionClient

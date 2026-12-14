import SquareKit.DependentProjectionInclusion
import SquareKit.DependentAdministrativeSyntax
import SquareKit.DependentPairStructuralMaps
import Mathlib.Logic.Equiv.Fin.Basic

/-! Generate a rule table from judgments in finite telescopes. Each row is
an assumption of this presentation. Reindexing a row checks every argument
at its substituted type. Closed proofs reindex. Open proofs additionally
require stability of their hypotheses. -/
namespace SquareKit.DependentPairJudgments.Contextual
open DependentTheoryMaps TypedSubstitution
variable {S T : Signature} {L : Type 1}

/-- Enumerate every variable once for the finitary inference signature. -/
def slots : {V : Type} → Context S V → Σ n, Fin n ≃ V
  | _, .empty => ⟨0, Equiv.equivOfIsEmpty _ _⟩
  | _, .extend Γ _ =>
    let e := slots Γ
    ⟨1 + e.1, finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) e.2)⟩

inductive Label (row : L → Judgment S) where
  | core (r : StructuralRule S)
  | given (l : L)
  | use (l : L) {V : Type} (Δ : Context S V) (σ : (row l).Scope → Expr S V)
      {n : Nat} (e : Fin n ≃ (row l).Scope)

abbrev rules (row : L → Judgment S) : Rules.{1, 1} (Judgment S) where
  Label := Label row
  count := fun r => match r with
    | .core r => r.schema.premises.length
    | .given _ => 0
    | .use _ _ _ (n := n) _ => n + 1
  premise := fun r => match r with
    | .core r => r.schema.premises.get
    | .given _ => Fin.elim0
    | .use l Δ σ e => Fin.cases (Judgment.ctx Δ)
      (fun i => Judgment.term Δ (σ (e i)) (Expr.subst σ ((row l).context.lookup (e i))))
  conclusion := fun r => match r with
    | .core r => r.schema.conclusion
    | .given l => row l
    | .use l Δ σ _ => ⟨_, Δ, (row l).form.subst σ⟩

variable {row : L → Judgment S} {H : Judgment S → Type}

def structural (row : L → Judgment S) : TheoryMap (structuralRules S) (rules row) id where
  certificate r := Derivation.rule (R := rules row) (.core r) (fun i => .hyp ⟨i, rfl⟩)

def given (l : L) : Derivation (rules row) H (row l) :=
  .rule (R := rules row) (.given l) (fun i => Fin.elim0 i)

def applyRow (l : L) {Δ : Context S V} {σ : (row l).Scope → Expr S V}
    (env : Typed (R := rules row) (H := H) (row l).context Δ σ) :
    Derivation (rules row) H ⟨_, Δ, (row l).form.subst σ⟩ :=
  .rule (R := rules row) (.use l Δ σ (slots (row l).context).2)
    (Fin.cases env.context fun _ => env.component _)

/-- Compose the substitution with the earlier assignment. No per-row proof is needed. -/
def localLaws (row : L → Judgment S) (H : Judgment S → Type) :
    Local (R := rules row) (H := H) where
  step r ih := by
    cases r with
    | core r => exact structuralStep (structural row) r ih
    | given l =>
      intro W Δ σ ts
      exact applyRow l ts
    | use l Γ ρ e =>
      intro W Δ σ ts
      change Proof Δ (((row l).form.subst ρ).subst σ)
      rw [Form.subst_comp]
      refine applyRow (row := row) l ⟨ts.context, fun v => ?_⟩
      have h := ih (Fin.succ (e.symm v)) Δ σ ts
      simp only [rules, Fin.cases_succ, Judgment.term, Form.subst, Expr.subst_comp,
        Equiv.apply_symm_apply] at h
      exact h

abbrev Closed (R : Rules.{1, 1} (Judgment S)) (j : Judgment S) := Derivation R (fun _ => Empty) j

/-- A proof with no holes can be specialized with arguments containing holes.
The arguments themselves need no additional hypothesis stability law. -/
def reindexClosed {Q : Rules.{1, 1} (Judgment S)}
    (laws : Local (R := Q) (H := H)) :
    {j : Judgment S} → Closed Q j → Reindexed (R := Q) (H := H) j
  | _, .hyp h => h.elim
  | _, .rule r ds => laws.step r fun i => reindexClosed laws (ds i)

/-- Give a target proof of each mapped row. The substitution cases then follow
from the target’s local laws and naturality of the syntax map. -/
def interpret (F : SyntaxMap S T) {Q : Rules.{1, 1} (Judgment T)}
    (core : TheoryMap (structuralRules T) Q id)
    (laws : ∀ h, Local (R := Q) (H := h))
    (image : ∀ l, Closed Q ((row l).map F)) :
    TheoryMap (rules row) Q (Judgment.map F) where
  certificate r := by
    cases r with
    | core r => exact ((structuralMap F).comp core).certificate r
    | given l => exact (image l).graft (fun _ h => Empty.elim h)
    | use l Δ σ e =>
      change Derivation _ _ (Judgment.map F ⟨_, Δ, (row l).form.subst σ⟩)
      rw [Judgment.map_substituted F (row l)]
      refine reindexClosed (laws _) (image l) _ _ ⟨?_, ?_⟩
      · exact .hyp ⟨0, rfl⟩
      · intro v
        refine .hyp ⟨(e.symm v).succ, ?_⟩
        simp only [Fin.cases_succ]
        erw [e.apply_symm_apply]
        exact Judgment.map_substitution_argument F (row l) Δ σ v

/-- Reuse a closed derivation in its original telescope, including all
operations used to derive it. Its free object variables are still in scope. -/
abbrev Entry (R : Rules.{1, 1} (Judgment S)) := Σ j, Closed R j

/-- Treating already derivable judgments as rows introduces no new closed
judgments if the original theory has structural rules and local substitution. -/
def recover {R : Rules.{1, 1} (Judgment S)} (core : TheoryMap (structuralRules S) R id)
    (laws : ∀ h, Local (R := R) (H := h)) :
    TheoryMap (rules (fun x : Entry R => x.1)) R id := by
  have h : Judgment.map (SyntaxMap.identity S) = id := funext Judgment.map_identity
  rw [← h]
  apply interpret _ core laws
  rintro ⟨j, d⟩
  rw [Judgment.map_identity]
  exact d

end SquareKit.DependentPairJudgments.Contextual

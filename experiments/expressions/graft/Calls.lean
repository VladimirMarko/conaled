import Replay
import Examples.IncrementalDependentCompositionalTrial
import Examples.IndependentPacket

namespace SquareKit.ContextualPacket
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient LanguagePacket
open IndependentPacket Judgment
open DependentPairComputedTyping (indexTyped)

abbrev plug (e f : Input) := IncrementalCompositional.replace (fun _ => f) e

abbrev requirement (base : Input) (_ : Unit) :=
  term (inputs base) (source base) (fiber base)

def replace (e : Input) : SingleV → PExpr SingleV := fun _ => e.expression

def typed (e : Input) : TypedSubstitution.Typed (R := projectionRules) (H := fun _ => Empty)
    Γn Γn (replace e) where
  context := contextN
  component v := by
    cases v with
    | inl i =>
      simpa [Γn, Context.lookup, replace, N, Form.subst, Expr.subst_rename,
        Proof, TypedSubstitution.Proof, Judgment.term] using indexTyped e
    | inr h => exact h.elim

def env (base e : Input) : CertificateEnvironment.Env (R := projectionRules)
    (premise := requirement base) (inputs base) (inputs (plug base e)) (Expr.lift (replace e)) := by
  have hb : Proof (type Γn (B (plug base e).expression)) :=
    declaration (.B Γn (plug base e).expression) (Fin.cases contextN (Fin.cases (indexTyped (plug base e)) (fun i => Fin.elim0 i)))
  have he : Expr.subst (replace e) (B base.expression) = B (plug base e).expression := by
    rw [DependentPairDeclarations.Terms.subst_B]
    exact congrArg B (IncrementalCompositional.expression_replace (fun _ => e) base)
  have ty : Proof (type Γn (Expr.subst (replace e) (B base.expression))) := he.symm ▸ hb
  have t := CertificateEnvironment.lift (TypedSubstitution.fullProjectionStructural false)
    (CertificateEnvironment.ofTyped (premise := requirement base) (typed e)) (B base.expression)
    (CertificateEnvironment.embed ty)
  rw [he] at t
  exact t

def call (base e : Input) :=
  CertificateEnvironment.apply (premise := requirement base) () (env base e)

variable {base : Input} (solution : Proof (requirement base ()))

def fill {j} (c : MetavariableCertificate projectionRules (requirement base) j) :=
  c.graft (TypedSubstitution.fullProjectionLocal false _) (fun _ h => Empty.elim h) (fun _ => solution)

theorem expanded (base e : Input) :
    (requirement base ()).form.subst (Expr.lift (replace e)) = .term (source (plug base e)) (fiber (plug base e)) := by
  have he : Expr.subst (replace e) base.expression = (plug base e).expression :=
    IncrementalCompositional.expression_replace (fun _ => e) base
  have hl : Expr.subst (Expr.lift (n := 1) (replace e)) (lifted base) = lifted (plug base e) := by
    unfold lifted
    rw [Expr.subst_rename, ← he, Expr.rename_subst]
    rfl
  simp [requirement, term, Form.subst, fiber, Elimination.instantiate, source, packed,
    hl, payload, familyB, N, B,
    DependentPairDeclarations.Projection.N, DependentPairDeclarations.Projection.B,
    Expr.lift]

def completed {b : Input} (d : Proof (requirement b ())) (e : Input) :
    Proof (term (inputs (plug b e)) (source (plug b e)) (fiber (plug b e))) :=
  (congrArg (fun f => Proof ⟨Slots, inputs (plug b e), f⟩) (expanded b e)).mp
    (fill d (call b e))

end SquareKit.ContextualPacket

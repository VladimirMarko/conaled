import Examples.IndependentPacket
import SquareKit.DependentCertificateEnvironments

/-! Apply one dependent packet proof under the payload binder and
under a further binder. The call label is observable before grafting. -/
namespace SquareKit.AssignmentRepair
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient LanguagePacket
open IndependentPacket Judgment
open DependentPairComputedTyping (indexTyped)

abbrev base : Input := .var m
abbrev requirement (_ : Bool) := term (inputs base) (source base) (fiber base)
abbrev Cert := MetavariableCertificate projectionRules requirement

def embed {j} (d : Proof j) : Cert j :=
  CertificateEnvironment.replay (fun _ h => Empty.elim h) d

def assignment (e : Input) : SingleV → PExpr SingleV := fun _ => e.expression

def shallow (e : Input) : CertificateEnvironment.Env (R := projectionRules)
    (premise := requirement) (inputs base) (inputs e) (Expr.lift (assignment e)) := by
  have env : CertificateEnvironment.Env (R := projectionRules)
      (premise := requirement) Γn Γn (assignment e) := by
    refine ⟨embed contextN, fun v => embed ?_⟩
    cases v with
    | inl i =>
      simpa [Γn, Context.lookup, assignment, N, Form.subst, Expr.subst_rename,
        Proof, TypedSubstitution.Proof, Judgment.term] using indexTyped e
    | inr h => exact h.elim
  have hb : Proof (type Γn (B e.expression)) :=
    declaration (.B Γn e.expression)
      (Fin.cases contextN (Fin.cases (indexTyped e) (fun i => Fin.elim0 i)))
  have he : Expr.subst (assignment e) (B base.expression) = B e.expression := by
    rw [DependentPairDeclarations.Terms.subst_B]
    rfl
  have t := CertificateEnvironment.lift (TypedSubstitution.fullProjectionStructural false)
    env (B base.expression) (embed (he.symm ▸ hb : Proof (type Γn _)))
  rw [he] at t
  exact t

def deep (e : Input) :=
  CertificateEnvironment.weakenTarget (TypedSubstitution.fullProjectionStructural false)
    (shallow e) N (embed (typeN _ (components e ⟨0,show 0 < 5 by decide⟩)))

def first (tag : Bool) (e : Input) := CertificateEnvironment.apply (premise := requirement) tag (shallow e)
def second (tag : Bool) (e : Input) := CertificateEnvironment.apply (premise := requirement) tag (deep e)

def reuse {j} (c : Cert j) : Proof j :=
  c.graft (TypedSubstitution.fullProjectionLocal false _) (fun _ h => Empty.elim h)
    (fun _ => IndependentPacket.native base)

def choice {j} : Cert j → Option Bool
  | .apply i _ _ _ _ => some i
  | _ => none

example (e : Input) : choice (second true e) ≠ choice (second false e) := by
  exact (by decide : some true ≠ some false)


theorem residual (e : Input) (tag : Bool) :
    (requirement tag).form.subst (Expr.lift (assignment e)) = .term (source e) (fiber e) := by
  have hl : Expr.subst (Expr.lift (n := 1) (assignment e)) (lifted base) = lifted e := by
    unfold lifted
    rw [Expr.subst_rename]
    rfl
  simp [requirement, term, Form.subst, fiber, Elimination.instantiate, source, packed,
    hl, payload, familyB, N, B, DependentPairDeclarations.Projection.N,
    DependentPairDeclarations.Projection.B, Expr.lift]

def earlier (e : Input) (tag : Bool) : Proof (term (inputs e) (source e) (fiber e)) :=
  (congrArg (fun f => Proof ⟨Slots,inputs e,f⟩) (residual e tag)).mp (reuse (first tag e))

def later (e : Input) (tag : Bool) :
    Proof (term (.extend (inputs e) N) (Expr.rename Sum.inr (source e))
      (Expr.rename Sum.inr (fiber e))) := by
  have h := reuse (second tag e)
  change Proof ⟨_,_,Form.subst _ (.term _ _)⟩ at h
  simp only [Form.subst] at h
  have he := residual e tag
  change Form.term _ _ = _ at he
  obtain ⟨hs,hf⟩ := Form.term.inj he
  rw [← hs,← hf,Expr.rename_subst,Expr.rename_subst]
  exact h

/-- The payload crosses the new binder. Slot zero is a fresh natural. -/
theorem no_capture :
    Expr.rename Sum.inr payload ≠ (Expr.var (.inl 0) : PExpr (Fin 1 ⊕ Slots)) := by
  intro h
  cases h

/-- Change the open argument itself at a fixed valuation. -/
def before := earlier (.double base) false
def after := later base false

example : key (.double base) 2 = 4 ∧ key base 2 = 2 := by decide

example : assignment (.double base) m ≠ assignment base m := by
  intro h
  cases h

example : readBack (.double base) 2 5 = some (direct (.double base) 2 ⟨5,by decide⟩) ∧
    readBack base 2 5 = none :=
  ⟨replay (.double base) 2 ⟨5,by decide⟩, readBack_eq_none_of_out_of_bounds _ _ _ (by decide)⟩

end SquareKit.AssignmentRepair

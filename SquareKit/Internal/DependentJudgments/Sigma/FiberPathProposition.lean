import SquareKit.Internal.DependentJudgments.Sigma.HigherIdentity
import SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding

/-! The higher proposition witness for the exact path-fiber encoder target. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathProposition
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open SquareKit.Internal.DependentJudgments.Sigma FiberPathEncoding
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ A B e x y p d : Sigma.Expression V}
def exactTargetOpen (hB : Sigma.Ty (Ω := Ω) Γ B)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy B (Sigma.weaken Γ A)) e)
    (hx : Sigma.Tm (Ω := Ω) Γ A x) (hy : Sigma.Tm (Ω := Ω) Γ A y)
    (hp : Sigma.Tm (Ω := Ω) Γ (imagePath Γ A B e x y) p)
    (hd : Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ (imagePath Γ A B e x y))
      (Sigma.pairwiseBody Γ (imagePath Γ A B e x y)) d) :
    Σ t, Sigma.Tm (Ω := Ω)
      (Sigma.pairwiseContext (Sigma.extend Γ (domainPath A x y)) (targetBody Γ A B e x y p))
      (Sigma.pairwiseBody (Sigma.extend Γ (domainPath A x y)) (targetBody Γ A B e x y p)) t :=
  Sigma.HigherIdentity.graphSecondOpen (hx.identity hy)
    ((imageTyped hB he hx).identity (imageTyped hB he hy))
    (actionBodyTyped hB he hx hy) hp hd

abbrev exactPremises : Fin 6 → Sigma.Judgment (Fin 8) :=
  ![Sigma.family (.var 0) (.var 2),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
    Sigma.term (.var 0) (.var 1) (.var 4), Sigma.term (.var 0) (.var 1) (.var 5),
    Sigma.term (.var 0) (imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6),
    Sigma.term (Sigma.pairwiseContext (.var 0) (imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
      (Sigma.pairwiseBody (.var 0) (imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) (.var 7)]
def exactTemplate := exactTargetOpen (Ω := List.ofFn exactPremises)
  (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  (.hypothesis (List.mem_ofFn.mpr ⟨4,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨5,rfl⟩))
abbrev exactRule : Rule Sigma.signature := {
  parameterCount := 8, hypotheses := 6, premise := exactPremises,
  conclusion := Sigma.term
    (Sigma.pairwiseContext (Sigma.extend (.var 0) (domainPath (.var 1) (.var 4) (.var 5)))
      (targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)))
    (Sigma.pairwiseBody (Sigma.extend (.var 0) (domainPath (.var 1) (.var 4) (.var 5)))
      (targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) exactTemplate.1 }
def exactRuleDerivation : Derivation Sigma.theory (List.ofFn exactRule.premise) exactRule.conclusion := exactTemplate.2

namespace SyntaxNat
open SquareKit.Internal.DependentJudgments.Sigma
variable {V W : Type}
@[local simp] private theorem subst_identity (A x y : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (Sigma.identity A x y).subst ρ = Sigma.identity (A.subst ρ) (x.subst ρ) (y.subst ρ) := by
  simp only [Sigma.identity, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_reflexivity {W : Type} (A x : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (reflexivity A x).subst ρ = reflexivity (A.subst ρ) (x.subst ρ) := by
  simp only [reflexivity, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_path (A x : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (Sigma.path A x).subst ρ = Sigma.path (A.subst ρ) (x.subst ρ) := by
  simp only [Sigma.path, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_telNil {W : Type} (Γ : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (telNil Γ).subst ρ = telNil (Γ.subst ρ) := by
  simp only [telNil, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i; rfl
@[local simp] private theorem subst_j {W : Type} (A x T D d : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (j A x T D d).subst ρ = j (A.subst ρ) (x.subst ρ) (T.subst ρ) (D.subst ρ) (d.subst ρ) := by
  simp only [j, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_sectionSub {W : Type} (Γ A x : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (sectionSub Γ A x).subst ρ = sectionSub (Γ.subst ρ) (A.subst ρ) (x.subst ρ) := by
  simp [sectionSub]
@[local simp] private theorem subst_pathFamily {W : Type} (Γ A x : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (pathFamily Γ A x).subst ρ = pathFamily (Γ.subst ρ) (A.subst ρ) (x.subst ρ) := by
  simp [pathFamily]
@[local simp] private theorem subst_endpoint {W : Type} (Γ A x y p : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (endpoint Γ A x y p).subst ρ = endpoint (Γ.subst ρ) (A.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) := by
  simp [endpoint]
@[local simp] private theorem subst_basedJ {W : Type} (A x D d : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (basedJ A x D d).subst ρ = basedJ (A.subst ρ) (x.subst ρ) (D.subst ρ) (d.subst ρ) := by
  simp [basedJ]
@[local simp] private theorem subst_transportMotive {W : Type} (Γ A B x : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (transportMotive Γ A B x).subst ρ = transportMotive (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (x.subst ρ) := by
  simp [transportMotive]
@[local simp] private theorem subst_ordinaryAp {W : Type} (Γ A C x y p t : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (ordinaryAp Γ A C x y p t).subst ρ =
      ordinaryAp (Γ.subst ρ) (A.subst ρ) (C.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) (t.subst ρ) := by
  simp [ordinaryAp, ordinaryApMotive, ordinaryApLeft, ordinaryApBranch, ordinaryApply]
theorem action_subst (Γ A B e x y : Sigma.Expression V) (ρ : V → Sigma.Expression W) :
    (Sigma.FiberPathEncoding.actionBody Γ A B e x y).subst ρ = Sigma.FiberPathEncoding.actionBody
      (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (e.subst ρ) (x.subst ρ) (y.subst ρ) := by
  simp [Sigma.FiberPathEncoding.actionBody, Sigma.FiberPathEncoding.domainPath, Sigma.lift]
end SyntaxNat
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathProposition

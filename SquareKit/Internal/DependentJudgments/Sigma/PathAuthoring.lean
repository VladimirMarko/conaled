import SquareKit.Internal.DependentJudgments.Sigma.DerivedEliminationLaws
import SquareKit.Internal.DependentJudgments.OrdinaryActionSource
import SquareKit.GuardedRuleInterpretation

/-! Typed contextual path constructions in the original Sigma theory. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma
open GuardedTheory
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
abbrev identity (A x y : Expression V) : Expression V := .app (.inl (.inr .identity)) ![A, x, y]
abbrev reflexivity (A x : Expression V) : Expression V := .app (.inl (.inr .reflexivity)) ![A, x]
abbrev path (A x : Expression V) : Expression V := .app (.inl (.inr .path)) ![A, x]
abbrev root (A x : Expression V) : Expression V := .app (.inl (.inr .root)) ![A, x]
abbrev telNil (Γ : Expression V) : Expression V := .app (.inl (.inr .telNil)) ![Γ]
abbrev j (A x T D d : Expression V) : Expression V := .app (.inl (.inr .j)) ![A, x, T, D, d]

variable {Γ Δ Θ Ξ A B C σ τ υ x y z p q t u D d : Expression V}
abbrev sectionSub (Γ A x : Expression V) : Expression V := pairSub A (identitySub Γ) x
abbrev pathFamily (Γ A x : Expression V) : Expression V :=
  identity (subTy A (weaken Γ A)) (subTm x (weaken Γ A)) (generic Γ A)
abbrev endpoint (Γ A x y p : Expression V) : Expression V :=
  Sigma.pairSub (Sigma.pathFamily Γ A x) (Sigma.sectionSub Γ A y) p
abbrev basedJ (A x D d : Expression V) : Expression V := Sigma.j A x (Sigma.telNil (Sigma.path A x)) D d
abbrev transportMotive (Γ A B x : Expression V) : Expression V :=
  Sigma.subTy B (Sigma.weaken (Sigma.extend Γ A) (Sigma.pathFamily Γ A x))
abbrev transport (Γ A B x y p u : Expression V) : Expression V :=
  Sigma.subTm (Sigma.basedJ A x (Sigma.transportMotive Γ A B x) u) (Sigma.endpoint Γ A x y p)
abbrev concat (Γ A x y z p q : Expression V) : Expression V :=
  transport Γ A (Sigma.pathFamily Γ A x) y z q p
abbrev transportGeneric (Γ A B x u : Expression V) : Expression V :=
  Sigma.basedJ A x (Sigma.transportMotive Γ A B x) u
abbrev ordinaryApply (Γ A x t : Expression V) := Sigma.subTm t (Sigma.sectionSub Γ A x)
abbrev ordinaryApLeft (Γ A x t : Expression V) :=
 Sigma.subTm (Sigma.subTm (ordinaryApply Γ A x t) (Sigma.weaken Γ A))
  (Sigma.weaken (Sigma.extend Γ A) (Sigma.pathFamily Γ A x))
abbrev ordinaryApMotive (Γ A C x t : Expression V) :=
 Sigma.identity (Sigma.transportMotive Γ A (Sigma.subTy C (Sigma.weaken Γ A)) x) (ordinaryApLeft Γ A x t)
  (Sigma.subTm t (Sigma.weaken (Sigma.extend Γ A) (Sigma.pathFamily Γ A x)))
abbrev ordinaryApBranch (Γ A C x t : Expression V) := Sigma.reflexivity C (ordinaryApply Γ A x t)
abbrev ordinaryAp (Γ A C x y p t : Expression V) :=
 Sigma.subTm (Sigma.basedJ A x (ordinaryApMotive Γ A C x t) (ordinaryApBranch Γ A C x t)) (Sigma.endpoint Γ A x y p)
@[local simp] private theorem inl_context (Γ : Contextual.Expression V) :
    (Contextual.context Γ).inl Sigma.extraSignature = context (Γ.inl Sigma.extraSignature) := by
  simp only [Contextual.context, context, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_family (Γ A : Contextual.Expression V) :
    (Contextual.family Γ A).inl Sigma.extraSignature = family (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) := by
  simp only [Contextual.family, family, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_term (Γ A t : Contextual.Expression V) :
    (Contextual.term Γ A t).inl Sigma.extraSignature = term (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (t.inl Sigma.extraSignature) := by
  simp only [Contextual.term, term, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_substitution (Δ Γ σ : Contextual.Expression V) :
    (Contextual.substitution Δ Γ σ).inl Sigma.extraSignature = substitution (Δ.inl Sigma.extraSignature) (Γ.inl Sigma.extraSignature) (σ.inl Sigma.extraSignature) := by
  simp only [Contextual.substitution, substitution, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_extend (Γ A : Contextual.Expression V) :
    (Contextual.extend Γ A).inl Sigma.extraSignature = extend (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) := by
  simp only [Contextual.extend, extend, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_identitySub (Γ : Contextual.Expression V) :
    (Contextual.identitySub Γ).inl Sigma.extraSignature = identitySub (Γ.inl Sigma.extraSignature) := by
  simp only [Contextual.identitySub, identitySub, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_comp (σ τ : Contextual.Expression V) :
    (Contextual.comp σ τ).inl Sigma.extraSignature = comp (σ.inl Sigma.extraSignature) (τ.inl Sigma.extraSignature) := by
  simp only [Contextual.comp, comp, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_subTy (A σ : Contextual.Expression V) :
    (Contextual.subTy A σ).inl Sigma.extraSignature = subTy (A.inl Sigma.extraSignature) (σ.inl Sigma.extraSignature) := by
  simp only [Contextual.subTy, subTy, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_subTm (t σ : Contextual.Expression V) :
    (Contextual.subTm t σ).inl Sigma.extraSignature = subTm (t.inl Sigma.extraSignature) (σ.inl Sigma.extraSignature) := by
  simp only [Contextual.subTm, subTm, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_weaken (Γ A : Contextual.Expression V) :
    (Contextual.weaken Γ A).inl Sigma.extraSignature = weaken (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) := by
  simp only [Contextual.weaken, weaken, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_generic (Γ A : Contextual.Expression V) :
    (Contextual.generic Γ A).inl Sigma.extraSignature = generic (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) := by
  simp only [Contextual.generic, generic, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_pair (A σ t : Contextual.Expression V) :
    (Contextual.pair A σ t).inl Sigma.extraSignature = pairSub (A.inl Sigma.extraSignature) (σ.inl Sigma.extraSignature) (t.inl Sigma.extraSignature) := by
  simp only [Contextual.pair, pairSub, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_identity (A x y : Contextual.Expression V) :
    (Contextual.identity A x y).inl Sigma.extraSignature = identity (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (y.inl Sigma.extraSignature) := by
  simp only [Contextual.identity, identity, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_identity {W : Type} (A x y : Expression V) (ρ : V → Expression W) :
    (identity A x y).subst ρ = identity (A.subst ρ) (x.subst ρ) (y.subst ρ) := by
  simp only [identity, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_reflexivity (A x : Contextual.Expression V) :
    (Contextual.reflexivity A x).inl Sigma.extraSignature = reflexivity (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp only [Contextual.reflexivity, reflexivity, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_reflexivity {W : Type} (A x : Expression V) (ρ : V → Expression W) :
    (reflexivity A x).subst ρ = reflexivity (A.subst ρ) (x.subst ρ) := by
  simp only [reflexivity, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_path (A x : Contextual.Expression V) :
    (Contextual.path A x).inl Sigma.extraSignature = path (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp only [Contextual.path, path, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_path {W : Type} (A x : Expression V) (ρ : V → Expression W) :
    (path A x).subst ρ = path (A.subst ρ) (x.subst ρ) := by
  simp only [path, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_root (A x : Contextual.Expression V) :
    (Contextual.root A x).inl Sigma.extraSignature = root (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp only [Contextual.root, root, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_root {W : Type} (A x : Expression V) (ρ : V → Expression W) :
    (root A x).subst ρ = root (A.subst ρ) (x.subst ρ) := by
  simp only [root, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_telNil (Γ : Contextual.Expression V) :
    (Contextual.telNil Γ).inl Sigma.extraSignature = telNil (Γ.inl Sigma.extraSignature) := by
  simp only [Contextual.telNil, telNil, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_telNil {W : Type} (Γ : Expression V) (ρ : V → Expression W) :
    (telNil Γ).subst ρ = telNil (Γ.subst ρ) := by
  simp only [telNil, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_j (A x T D d : Contextual.Expression V) :
    (Contextual.j A x T D d).inl Sigma.extraSignature = j (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (T.inl Sigma.extraSignature) (D.inl Sigma.extraSignature) (d.inl Sigma.extraSignature) := by
  simp only [Contextual.j, j, Term.inl, Atom.inl, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem subst_j {W : Type} (A x T D d : Expression V) (ρ : V → Expression W) :
    (j A x T D d).subst ρ = j (A.subst ρ) (x.subst ρ) (T.subst ρ) (D.subst ρ) (d.subst ρ) := by
  simp only [j, Term.subst, Atom.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem inl_sectionSub (Γ A x : Contextual.Expression V) :
    (Contextual.sectionSub Γ A x).inl Sigma.extraSignature = sectionSub (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp [Contextual.sectionSub, sectionSub]
@[local simp] private theorem subst_sectionSub {W : Type} (Γ A x : Expression V) (ρ : V → Expression W) :
    (sectionSub Γ A x).subst ρ = sectionSub (Γ.subst ρ) (A.subst ρ) (x.subst ρ) := by
  simp [Contextual.sectionSub, sectionSub]
@[local simp] private theorem inl_pathFamily (Γ A x : Contextual.Expression V) :
    (Contextual.pathFamily Γ A x).inl Sigma.extraSignature = pathFamily (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp [Contextual.pathFamily, pathFamily]
@[local simp] private theorem subst_pathFamily {W : Type} (Γ A x : Expression V) (ρ : V → Expression W) :
    (pathFamily Γ A x).subst ρ = pathFamily (Γ.subst ρ) (A.subst ρ) (x.subst ρ) := by
  simp [Contextual.pathFamily, pathFamily]
@[local simp] private theorem inl_endpoint (Γ A x y p : Contextual.Expression V) :
    (Contextual.endpoint Γ A x y p).inl Sigma.extraSignature = endpoint (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (y.inl Sigma.extraSignature) (p.inl Sigma.extraSignature) := by
  simp [Contextual.endpoint, endpoint]
@[local simp] private theorem subst_endpoint {W : Type} (Γ A x y p : Expression V) (ρ : V → Expression W) :
    (endpoint Γ A x y p).subst ρ = endpoint (Γ.subst ρ) (A.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) := by
  simp [Contextual.endpoint, endpoint]
@[local simp] private theorem inl_basedJ (A x D d : Contextual.Expression V) :
    (Contextual.basedJ A x D d).inl Sigma.extraSignature = basedJ (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (D.inl Sigma.extraSignature) (d.inl Sigma.extraSignature) := by
  simp [Contextual.basedJ, basedJ]
@[local simp] private theorem subst_basedJ {W : Type} (A x D d : Expression V) (ρ : V → Expression W) :
    (basedJ A x D d).subst ρ = basedJ (A.subst ρ) (x.subst ρ) (D.subst ρ) (d.subst ρ) := by
  simp [Contextual.basedJ, basedJ]
@[local simp] private theorem inl_transportMotive (Γ A B x : Contextual.Expression V) :
    (Contextual.transportMotive Γ A B x).inl Sigma.extraSignature = transportMotive (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (B.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) := by
  simp [Contextual.transportMotive, transportMotive]
@[local simp] private theorem subst_transportMotive {W : Type} (Γ A B x : Expression V) (ρ : V → Expression W) :
    (transportMotive Γ A B x).subst ρ = transportMotive (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (x.subst ρ) := by
  simp [Contextual.transportMotive, transportMotive]
@[local simp] private theorem inl_transport (Γ A B x y p u : Contextual.Expression V) :
    (Contextual.transport Γ A B x y p u).inl Sigma.extraSignature = transport (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (B.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (y.inl Sigma.extraSignature) (p.inl Sigma.extraSignature) (u.inl Sigma.extraSignature) := by
  simp [Contextual.transport, transport]
@[local simp] private theorem subst_transport {W : Type} (Γ A B x y p u : Expression V) (ρ : V → Expression W) :
    (transport Γ A B x y p u).subst ρ = transport (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) (u.subst ρ) := by
  simp [Contextual.transport, transport]
@[local simp] private theorem inl_concat (Γ A x y z p q : Contextual.Expression V) :
    (Contextual.concat Γ A x y z p q).inl Sigma.extraSignature = concat (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (y.inl Sigma.extraSignature) (z.inl Sigma.extraSignature) (p.inl Sigma.extraSignature) (q.inl Sigma.extraSignature) := by
  simp [Contextual.concat, concat]
@[local simp] private theorem subst_concat {W : Type} (Γ A x y z p q : Expression V) (ρ : V → Expression W) :
    (concat Γ A x y z p q).subst ρ = concat (Γ.subst ρ) (A.subst ρ) (x.subst ρ) (y.subst ρ) (z.subst ρ) (p.subst ρ) (q.subst ρ) := by
  simp [Contextual.concat, concat]
@[local simp] private theorem inl_transportGeneric (Γ A B x u : Contextual.Expression V) :
    (Contextual.transportGeneric Γ A B x u).inl Sigma.extraSignature = transportGeneric (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (B.inl Sigma.extraSignature) (x.inl Sigma.extraSignature) (u.inl Sigma.extraSignature) := by
  simp [Contextual.transport, transport]
@[local simp] private theorem subst_transportGeneric {W : Type} (Γ A B x u : Expression V) (ρ : V → Expression W) :
    (transportGeneric Γ A B x u).subst ρ = transportGeneric (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (x.subst ρ) (u.subst ρ) := by
  simp [Contextual.transport, transport]
@[local simp] private theorem inl_variable (v : V) :
    (Term.var v : Contextual.Expression V).inl Sigma.extraSignature = .var v := rfl
@[local simp] private theorem subst_variable {W : Type} (v : V) (ρ : V → Expression W) :
    (Term.var v : Expression V).subst ρ = ρ v := rfl
@[local simp] private theorem inl_equal (a b : Contextual.Expression V) :
    (Atom.eq a b).inl Sigma.extraSignature = Atom.eq (a.inl Sigma.extraSignature) (b.inl Sigma.extraSignature) := rfl
@[local simp] private theorem subst_equal {W : Type} (a b : Expression V) (ρ : V → Expression W) :
    (Atom.eq a b).subst ρ = Atom.eq (a.subst ρ) (b.subst ρ) := rfl
private def fromContextual {n : Nat} {prem : List (Contextual.Judgment (Fin n))}
    {out : Contextual.Judgment (Fin n)} (d : Derivation Contextual.theory prem out)
    (σ : Fin n → Expression V)
    (h : ∀ p ∈ prem, Derivation theory Ω ((p.inl Sigma.extraSignature).subst σ)) :
    Derivation theory Ω ((out.inl Sigma.extraSignature).subst σ) := by
  let r : Rule Sigma.signature := {
    parameterCount := n
    hypotheses := prem.length
    premise := fun i => (prem[(i : Nat)]).inl Sigma.extraSignature
    conclusion := out.inl Sigma.extraSignature }
  have cert : Derivation theory (List.ofFn r.premise) r.conclusion := by
    simpa only [r, List.ofFn_getElem_eq_map] using Sigma.retain d
  exact Derivation.instantiateRule (r := r) cert σ (fun i => h _ (List.getElem_mem i.isLt))

def Ctx.identity (hΓ : Ctx (Ω := Ω) Γ) : Sub (Ω := Ω) Γ Γ (identitySub Γ) := by
  let prem : List (Contextual.Judgment (Fin 1)) := [Contextual.context  (.var 0)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 0) (.var 0) (Contextual.identitySub (.var 0))) :=
    Contextual.Ctx.identity (Γ := .var 0) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hΓ
  exact False.elim (by simp_all [prem])

def Ty.context (hA : Ty (Ω := Ω) Γ A) : Ctx (Ω := Ω) Γ := by
  let prem : List (Contextual.Judgment (Fin 2)) := [Contextual.family  (.var 0) (.var 1)]
  have dt : Derivation Contextual.theory prem (Contextual.context  (.var 0)) :=
    Contextual.Ty.context (Γ := .var 0) (A := .var 1) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  exact False.elim (by simp_all [prem])

def Tm.family (ht : Tm (Ω := Ω) Γ A t) : Ty (Ω := Ω) Γ A := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.family  (.var 0) (.var 1)) :=
    Contextual.Tm.family (Γ := .var 0) (A := .var 1) (t := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using ht
  exact False.elim (by simp_all [prem])

def Ty.subId (hA : Ty (Ω := Ω) Γ A) : Equal (Ω := Ω) (subTy A (identitySub Γ)) A := by
  let prem : List (Contextual.Judgment (Fin 2)) := [Contextual.family  (.var 0) (.var 1)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (.var 1) (Contextual.identitySub (.var 0))) (.var 1)) :=
    Contextual.Ty.subId (Γ := .var 0) (A := .var 1) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  exact False.elim (by simp_all [prem])

def Ty.weakenPair (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ)
    (ht : Tm (Ω := Ω) Δ (subTy A σ) t) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.weaken Γ A) (Sigma.pairSub A σ t)) σ := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.family  (.var 0) (.var 2),
    Contextual.substitution  (.var 1) (.var 0) (.var 3),
    Contextual.term  (.var 1) (Contextual.subTy (.var 2) (.var 3)) (.var 4)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.weaken (.var 0) (.var 2)) (Contextual.pair (.var 2) (.var 3) (.var 4))) (.var 3)) :=
    Contextual.Ty.weakenPair (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (t := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, A, σ, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using ht
  exact False.elim (by simp_all [prem])

def Ty.variablePair (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ)
    (ht : Tm (Ω := Ω) Δ (subTy A σ) t) :
    Equal (Ω := Ω) (subTm (Sigma.generic Γ A) (Sigma.pairSub A σ t)) t := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.family  (.var 0) (.var 2),
    Contextual.substitution  (.var 1) (.var 0) (.var 3),
    Contextual.term  (.var 1) (Contextual.subTy (.var 2) (.var 3)) (.var 4)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTm (Contextual.generic (.var 0) (.var 2)) (Contextual.pair (.var 2) (.var 3) (.var 4))) (.var 4)) :=
    Contextual.Ty.variablePair (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (t := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, A, σ, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using ht
  exact False.elim (by simp_all [prem])

def Ty.pairComp (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ)
    (ht : Tm (Ω := Ω) Δ (subTy A σ) t) (hτ : Sub (Ω := Ω) Θ Δ τ) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.pairSub A σ t) τ)
      (Sigma.pairSub A (Sigma.comp σ τ) (subTm t τ)) := by
  let prem : List (Contextual.Judgment (Fin 7)) := [Contextual.family  (.var 0) (.var 3),
    Contextual.substitution  (.var 1) (.var 0) (.var 4),
    Contextual.term  (.var 1) (Contextual.subTy (.var 3) (.var 4)) (.var 6),
    Contextual.substitution  (.var 2) (.var 1) (.var 5)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.pair (.var 3) (.var 4) (.var 6)) (.var 5))
      (Contextual.pair (.var 3) (Contextual.comp (.var 4) (.var 5)) (Contextual.subTm (.var 6) (.var 5)))) :=
    Contextual.Ty.pairComp (Γ := .var 0) (Δ := .var 1) (Θ := .var 2) (A := .var 3) (σ := .var 4) (τ := .var 5) (t := .var 6) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, Θ, A, σ, τ, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using ht
  by_cases h3 : e = prem[3]
  · subst e
    simpa [prem] using hτ
  exact False.elim (by simp_all [prem])

def Sub.idLeft (hσ : Sub (Ω := Ω) Δ Γ σ) : Equal (Ω := Ω) (Sigma.comp (identitySub Γ) σ) σ := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.substitution  (.var 1) (.var 0) (.var 2)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.identitySub (.var 0)) (.var 2)) (.var 2)) :=
    Contextual.Sub.idLeft (Γ := .var 0) (Δ := .var 1) (σ := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, σ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hσ
  exact False.elim (by simp_all [prem])

def Sub.idRight (hσ : Sub (Ω := Ω) Δ Γ σ) : Equal (Ω := Ω) (Sigma.comp σ (identitySub Δ)) σ := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.substitution  (.var 1) (.var 0) (.var 2)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (.var 2) (Contextual.identitySub (.var 1))) (.var 2)) :=
    Contextual.Sub.idRight (Γ := .var 0) (Δ := .var 1) (σ := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, σ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hσ
  exact False.elim (by simp_all [prem])

def Sub.assoc {Ξ υ : Expression V} (hσ : Sub (Ω := Ω) Δ Γ σ) (hτ : Sub (Ω := Ω) Θ Δ τ)
    (hυ : Sub (Ω := Ω) Ξ Θ υ) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.comp σ τ) υ) (Sigma.comp σ (Sigma.comp τ υ)) := by
  let prem : List (Contextual.Judgment (Fin 7)) := [Contextual.substitution  (.var 1) (.var 0) (.var 4),
    Contextual.substitution  (.var 2) (.var 1) (.var 5),
    Contextual.substitution  (.var 3) (.var 2) (.var 6)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.comp (.var 4) (.var 5)) (.var 6)) (Contextual.comp (.var 4) (Contextual.comp (.var 5) (.var 6)))) :=
    Contextual.Sub.assoc (Γ := .var 0) (Δ := .var 1) (Θ := .var 2) (Ξ := .var 3) (σ := .var 4) (τ := .var 5) (υ := .var 6) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, Θ, Ξ, σ, τ, υ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hσ
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hτ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hυ
  exact False.elim (by simp_all [prem])

def Tm.identity (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) : Ty (Ω := Ω) Γ (Sigma.identity A x y) := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3)]
  have dt : Derivation Contextual.theory prem (Contextual.family  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3))) :=
    Contextual.Tm.identity (Γ := .var 0) (A := .var 1) (x := .var 2) (y := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x, y]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hy
  exact False.elim (by simp_all [prem])

def Tm.reflexivity (hx : Tm (Ω := Ω) Γ A x) : Tm (Ω := Ω) Γ (Sigma.identity A x x) (Sigma.reflexivity A x) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 2)) (Contextual.reflexivity (.var 1) (.var 2))) :=
    Contextual.Tm.reflexivity (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.identitySub (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) (hσ : Sub (Ω := Ω) Δ Γ σ) : Equal (Ω := Ω) (subTy (Sigma.identity A x y) σ) (Sigma.identity (subTy A σ) (subTm x σ) (subTm y σ)) := by
  let prem : List (Contextual.Judgment (Fin 6)) := [Contextual.term  (.var 0) (.var 2) (.var 4),
    Contextual.term  (.var 0) (.var 2) (.var 5),
    Contextual.substitution  (.var 1) (.var 0) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (Contextual.identity (.var 2) (.var 4) (.var 5)) (.var 3)) (Contextual.identity (Contextual.subTy (.var 2) (.var 3)) (Contextual.subTm (.var 4) (.var 3)) (Contextual.subTm (.var 5) (.var 3)))) :=
    Contextual.Tm.identitySub (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (x := .var 4) (y := .var 5) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, A, σ, x, y]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hy
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hσ
  exact False.elim (by simp_all [prem])

def Tm.root (hx : Tm (Ω := Ω) Γ A x) : Sub (Ω := Ω) Γ (Sigma.path A x) (Sigma.root A x) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 0) (Contextual.path (.var 1) (.var 2)) (Contextual.root (.var 1) (.var 2))) :=
    Contextual.Tm.root (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.rootProjection (hx : Tm (Ω := Ω) Γ A x) : Equal (Ω := Ω) (Sigma.comp (Sigma.weaken (Sigma.extend Γ A) (pathFamily Γ A x)) (Sigma.root A x)) (sectionSub Γ A x) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.weaken (Contextual.extend (.var 0) (.var 1)) (Contextual.pathFamily (.var 0) (.var 1) (.var 2))) (Contextual.root (.var 1) (.var 2))) (Contextual.sectionSub (.var 0) (.var 1) (.var 2))) :=
    Contextual.Tm.rootProjection (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Equal.subTy {a a' : Expression V} {b b' : Expression V} (h0 : Equal (Ω := Ω) a a') (h1 : Equal (Ω := Ω) b b') :
    Equal (Ω := Ω) (Sigma.subTy a b) (Sigma.subTy a' b') := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Atom.eq  (.var 0) (.var 1),
    Atom.eq  (.var 2) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (.var 0) (.var 2)) (Contextual.subTy (.var 1) (.var 3))) :=
    Contextual.Equal.subTy (a := .var 0) (a' := .var 1) (b := .var 2) (b' := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![a, a', b, b']
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using h0
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using h1
  exact False.elim (by simp_all [prem])

def Equal.subTm {a a' : Expression V} {b b' : Expression V} (h0 : Equal (Ω := Ω) a a') (h1 : Equal (Ω := Ω) b b') :
    Equal (Ω := Ω) (Sigma.subTm a b) (Sigma.subTm a' b') := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Atom.eq  (.var 0) (.var 1),
    Atom.eq  (.var 2) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTm (.var 0) (.var 2)) (Contextual.subTm (.var 1) (.var 3))) :=
    Contextual.Equal.subTm (a := .var 0) (a' := .var 1) (b := .var 2) (b' := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![a, a', b, b']
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using h0
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using h1
  exact False.elim (by simp_all [prem])

def Equal.comp {a a' : Expression V} {b b' : Expression V} (h0 : Equal (Ω := Ω) a a') (h1 : Equal (Ω := Ω) b b') :
    Equal (Ω := Ω) (Sigma.comp a b) (Sigma.comp a' b') := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Atom.eq  (.var 0) (.var 1),
    Atom.eq  (.var 2) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (.var 0) (.var 2)) (Contextual.comp (.var 1) (.var 3))) :=
    Contextual.Equal.comp (a := .var 0) (a' := .var 1) (b := .var 2) (b' := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![a, a', b, b']
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using h0
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using h1
  exact False.elim (by simp_all [prem])

def Equal.identity {a a' : Expression V} {b b' : Expression V} {c c' : Expression V} (h0 : Equal (Ω := Ω) a a') (h1 : Equal (Ω := Ω) b b') (h2 : Equal (Ω := Ω) c c') :
    Equal (Ω := Ω) (Sigma.identity a b c) (Sigma.identity a' b' c') := by
  let prem : List (Contextual.Judgment (Fin 6)) := [Atom.eq  (.var 0) (.var 1),
    Atom.eq  (.var 2) (.var 3),
    Atom.eq  (.var 4) (.var 5)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.identity (.var 0) (.var 2) (.var 4)) (Contextual.identity (.var 1) (.var 3) (.var 5))) :=
    Contextual.Equal.identity (a := .var 0) (a' := .var 1) (b := .var 2) (b' := .var 3) (c := .var 4) (c' := .var 5) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![a, a', b, b', c, c']
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using h0
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using h1
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using h2
  exact False.elim (by simp_all [prem])

def Equal.pairSub {a a' b b' c c' : Expression V}
    (hA : Equal (Ω := Ω) a a') (hσ : Equal (Ω := Ω) b b') (ht : Equal (Ω := Ω) c c') :
    Equal (Ω := Ω) (Sigma.pairSub a b c) (Sigma.pairSub a' b' c') := by
  let prem : List (Contextual.Judgment (Fin 6)) := [Atom.eq  (.var 0) (.var 1),
    Atom.eq  (.var 2) (.var 3),
    Atom.eq  (.var 4) (.var 5)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.pair (.var 0) (.var 2) (.var 4)) (Contextual.pair (.var 1) (.var 3) (.var 5))) :=
    Contextual.Equal.pair (a := .var 0) (a' := .var 1) (b := .var 2) (b' := .var 3) (c := .var 4) (c' := .var 5) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![a, a', b, b', c, c']
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using ht
  exact False.elim (by simp_all [prem])

def Tm.section (hx : Tm (Ω := Ω) Γ A x) : Sub (Ω := Ω) Γ (Sigma.extend Γ A) (Sigma.sectionSub Γ A x) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 0) (Contextual.extend (.var 0) (.var 1)) (Contextual.sectionSub (.var 0) (.var 1) (.var 2))) :=
    Contextual.Tm.section (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.pathProjection (hx : Tm (Ω := Ω) Γ A x) :
    Sub (Ω := Ω) (Sigma.path A x) (Sigma.extend Γ A) (Sigma.weaken (Sigma.extend Γ A) (Sigma.pathFamily Γ A x)) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (Contextual.path (.var 1) (.var 2)) (Contextual.extend (.var 0) (.var 1)) (Contextual.weaken (Contextual.extend (.var 0) (.var 1)) (Contextual.pathFamily (.var 0) (.var 1) (.var 2)))) :=
    Contextual.Tm.pathProjection (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.sectionWeaken (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.weaken Γ A) (Sigma.sectionSub Γ A x)) (Sigma.identitySub Γ) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.weaken (.var 0) (.var 1)) (Contextual.sectionSub (.var 0) (.var 1) (.var 2))) (Contextual.identitySub (.var 0))) :=
    Contextual.Tm.sectionWeaken (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.sectionGeneric (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.subTm (Sigma.generic Γ A) (Sigma.sectionSub Γ A x)) x := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term  (.var 0) (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTm (Contextual.generic (.var 0) (.var 1)) (Contextual.sectionSub (.var 0) (.var 1) (.var 2))) (.var 2)) :=
    Contextual.Tm.sectionGeneric (Γ := .var 0) (A := .var 1) (x := .var 2) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Ty.weakenSection (hB : Ty (Ω := Ω) Γ B) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.subTy (Sigma.subTy B (Sigma.weaken Γ A)) (Sigma.sectionSub Γ A x)) B := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Contextual.family  (.var 0) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (Contextual.subTy (.var 2) (Contextual.weaken (.var 0) (.var 1))) (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) (.var 2)) :=
    Contextual.Ty.weakenSection (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hB
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.weakenSection (ht : Tm (Ω := Ω) Γ B t) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.subTm (Sigma.subTm t (Sigma.weaken Γ A)) (Sigma.sectionSub Γ A x)) t := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.term  (.var 0) (.var 2) (.var 4),
    Contextual.term  (.var 0) (.var 1) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTm (Contextual.subTm (.var 4) (Contextual.weaken (.var 0) (.var 1))) (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) (.var 4)) :=
    Contextual.Tm.weakenSection (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (t := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, x, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using ht
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Tm.endpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p) : Sub (Ω := Ω) Γ (Sigma.path A x) (Sigma.endpoint Γ A x y p) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3)) (.var 4)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 0) (Contextual.path (.var 1) (.var 2)) (Contextual.endpoint (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :=
    Contextual.Tm.endpoint (Γ := .var 0) (A := .var 1) (x := .var 2) (y := .var 3) (p := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x, y, p]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hy
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hp
  exact False.elim (by simp_all [prem])

def Tm.endpointProjection (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.weaken (Sigma.extend Γ A) (Sigma.pathFamily Γ A x)) (Sigma.endpoint Γ A x y p))
      (Sigma.sectionSub Γ A y) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3)) (.var 4)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.comp (Contextual.weaken (Contextual.extend (.var 0) (.var 1)) (Contextual.pathFamily (.var 0) (.var 1) (.var 2))) (Contextual.endpoint (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
      (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) :=
    Contextual.Tm.endpointProjection (Γ := .var 0) (A := .var 1) (x := .var 2) (y := .var 3) (p := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x, y, p]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hy
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hp
  exact False.elim (by simp_all [prem])

def Tm.basedJ (hx : Tm (Ω := Ω) Γ A x) (hD : Ty (Ω := Ω) (Sigma.path A x) D)
    (hd : Tm (Ω := Ω) Γ (Sigma.subTy D (Sigma.root A x)) d) : Tm (Ω := Ω) (Sigma.path A x) D (Sigma.basedJ A x D d) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.family  (Contextual.path (.var 1) (.var 2)) (.var 3),
    Contextual.term  (.var 0) (Contextual.subTy (.var 3) (Contextual.root (.var 1) (.var 2))) (.var 4)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (Contextual.path (.var 1) (.var 2)) (.var 3) (Contextual.basedJ (.var 1) (.var 2) (.var 3) (.var 4))) :=
    Contextual.Tm.basedJ (Γ := .var 0) (A := .var 1) (x := .var 2) (D := .var 3) (d := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x, D, d]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hD
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hd
  exact False.elim (by simp_all [prem])

def Tm.basedJBeta (hx : Tm (Ω := Ω) Γ A x) (hD : Ty (Ω := Ω) (Sigma.path A x) D)
    (hd : Tm (Ω := Ω) Γ (Sigma.subTy D (Sigma.root A x)) d) :
    Equal (Ω := Ω) (Sigma.subTm (Sigma.basedJ A x D d) (Sigma.root A x)) d := by
  let r : Rule Contextual.signature := {
    parameterCount := 5
    hypotheses := 3
    premise := ![Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.family  (Contextual.path (.var 1) (.var 2)) (.var 3),
    Contextual.term  (.var 0) (Contextual.subTy (.var 3) (Contextual.root (.var 1) (.var 2))) (.var 4)]
    conclusion := (Atom.eq  (Contextual.subTm (Contextual.basedJ (.var 1) (.var 2) (.var 3) (.var 4)) (Contextual.root (.var 1) (.var 2))) (.var 4)) }
  have dt : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Tm.basedJBeta (Γ := .var 0) (A := .var 1) (x := .var 2) (D := .var 3) (d := .var 4) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
  have cert : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain dt
  have applied := Derivation.instantiateRule (r := r.inl Sigma.extraSignature) cert ![Γ, A, x, D, d] (Ω := Ω)
    (Fin.cases (by simpa [r, Rule.inl] using hx) (Fin.cases (by simpa [r, Rule.inl] using hD) (Fin.cases (by simpa [r, Rule.inl] using hd) (fun i => Fin.elim0 i))))
  simpa [r, Rule.inl, Contextual.ordinaryApply, ordinaryApply] using applied

def Ty.transportRoot (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.subTy (Sigma.transportMotive Γ A B x) (Sigma.root A x)) (Sigma.subTy B (Sigma.sectionSub Γ A x)) := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Contextual.family  (Contextual.extend (.var 0) (.var 1)) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (Contextual.transportMotive (.var 0) (.var 1) (.var 2) (.var 3)) (Contextual.root (.var 1) (.var 3))) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 3)))) :=
    Contextual.Ty.transportRoot (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, x]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hB
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hx
  exact False.elim (by simp_all [prem])

def Ty.transportEndpoint (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Equal (Ω := Ω) (Sigma.subTy (Sigma.transportMotive Γ A B x) (Sigma.endpoint Γ A x y p)) (Sigma.subTy B (Sigma.sectionSub Γ A y)) := by
  let prem : List (Contextual.Judgment (Fin 6)) := [Contextual.family  (Contextual.extend (.var 0) (.var 1)) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (.var 1) (.var 4),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 3) (.var 4)) (.var 5)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (Contextual.transportMotive (.var 0) (.var 1) (.var 2) (.var 3)) (Contextual.endpoint (.var 0) (.var 1) (.var 3) (.var 4) (.var 5))) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 4)))) :=
    Contextual.Ty.transportEndpoint (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (y := .var 4) (p := .var 5) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, x, y, p]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hB
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hx
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hy
  by_cases h3 : e = prem[3]
  · subst e
    simpa [prem] using hp
  exact False.elim (by simp_all [prem])

def Tm.transport (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p)
    (hu : Tm (Ω := Ω) Γ (Sigma.subTy B (Sigma.sectionSub Γ A x)) u) :
    Tm (Ω := Ω) Γ (Sigma.subTy B (Sigma.sectionSub Γ A y)) (Sigma.transport Γ A B x y p u) := by
  let r : Rule Contextual.signature := {
    parameterCount := 7
    hypotheses := 5
    premise := ![Contextual.family  (Contextual.extend (.var 0) (.var 1)) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (.var 1) (.var 4),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 3) (.var 4)) (.var 5),
    Contextual.term  (.var 0) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) (.var 6)]
    conclusion := (Contextual.term  (.var 0) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 4))) (Contextual.transport (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) }
  have dt : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Tm.transport (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (y := .var 4) (p := .var 5) (u := .var 6) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
  have cert : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain dt
  have applied := Derivation.instantiateRule (r := r.inl Sigma.extraSignature) cert ![Γ, A, B, x, y, p, u] (Ω := Ω)
    (Fin.cases (by simpa [r, Rule.inl] using hB) (Fin.cases (by simpa [r, Rule.inl] using hx) (Fin.cases (by simpa [r, Rule.inl] using hy) (Fin.cases (by simpa [r, Rule.inl] using hp) (Fin.cases (by simpa [r, Rule.inl] using hu) (fun i => Fin.elim0 i))))))
  simpa [r, Rule.inl, Contextual.ordinaryApply, ordinaryApply] using applied

def Tm.concat (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hz : Tm (Ω := Ω) Γ A z) (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p)
    (hq : Tm (Ω := Ω) Γ (Sigma.identity A y z) q) :
    Tm (Ω := Ω) Γ (Sigma.identity A x z) (Sigma.concat Γ A x y z p q) := by
  let prem : List (Contextual.Judgment (Fin 7)) := [Contextual.term  (.var 0) (.var 1) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (.var 1) (.var 4),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3)) (.var 5),
    Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 3) (.var 4)) (.var 6)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 4)) (Contextual.concat (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
    Contextual.Tm.concat (Γ := .var 0) (A := .var 1) (x := .var 2) (y := .var 3) (z := .var 4) (p := .var 5) (q := .var 6) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, x, y, z, p, q]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hx
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hy
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hz
  by_cases h3 : e = prem[3]
  · subst e
    simpa [prem] using hp
  by_cases h4 : e = prem[4]
  · subst e
    simpa [prem] using hq
  exact False.elim (by simp_all [prem])

def Tm.transportGeneric (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hu : Tm (Ω := Ω) Γ (Sigma.subTy B (Sigma.sectionSub Γ A x)) u) :
    Tm (Ω := Ω) (Sigma.path A x) (Sigma.transportMotive Γ A B x) (Sigma.transportGeneric Γ A B x u) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.family  (Contextual.extend (.var 0) (.var 1)) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) (.var 4)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (Contextual.path (.var 1) (.var 3)) (Contextual.transportMotive (.var 0) (.var 1) (.var 2) (.var 3)) (Contextual.transportGeneric (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :=
    Contextual.Tm.transportGeneric (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (u := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, x, u]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hB
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hx
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hu
  exact False.elim (by simp_all [prem])

def Tm.transportGenericRoot (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hu : Tm (Ω := Ω) Γ (Sigma.subTy B (Sigma.sectionSub Γ A x)) u) :
    Equal (Ω := Ω) (Sigma.subTm (Sigma.transportGeneric Γ A B x u) (Sigma.root A x)) u := by
  let r : Rule Contextual.signature := {
    parameterCount := 5
    hypotheses := 3
    premise := ![Contextual.family  (Contextual.extend (.var 0) (.var 1)) (.var 2),
    Contextual.term  (.var 0) (.var 1) (.var 3),
    Contextual.term  (.var 0) (Contextual.subTy (.var 2) (Contextual.sectionSub (.var 0) (.var 1) (.var 3))) (.var 4)]
    conclusion := (Atom.eq  (Contextual.subTm (Contextual.transportGeneric (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (Contextual.root (.var 1) (.var 3))) (.var 4)) }
  have dt : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Tm.transportGenericRoot (Γ := .var 0) (A := .var 1) (B := .var 2) (x := .var 3) (u := .var 4) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
  have cert : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain dt
  have applied := Derivation.instantiateRule (r := r.inl Sigma.extraSignature) cert ![Γ, A, B, x, u] (Ω := Ω)
    (Fin.cases (by simpa [r, Rule.inl] using hB) (Fin.cases (by simpa [r, Rule.inl] using hx) (Fin.cases (by simpa [r, Rule.inl] using hu) (fun i => Fin.elim0 i))))
  simpa [r, Rule.inl, Contextual.ordinaryApply, ordinaryApply] using applied

def Ty.extend (hA : Ty (Ω := Ω) Γ A) : Ctx (Ω := Ω) (Sigma.extend Γ A) := by
  let prem : List (Contextual.Judgment (Fin 2)) := [Contextual.family  (.var 0) (.var 1)]
  have dt : Derivation Contextual.theory prem (Contextual.context  (Contextual.extend (.var 0) (.var 1))) :=
    Contextual.Ty.extend (Γ := .var 0) (A := .var 1) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  exact False.elim (by simp_all [prem])

def Ty.weaken (hA : Ty (Ω := Ω) Γ A) : Sub (Ω := Ω) (Sigma.extend Γ A) Γ (Sigma.weaken Γ A) := by
  let prem : List (Contextual.Judgment (Fin 2)) := [Contextual.family  (.var 0) (.var 1)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (Contextual.extend (.var 0) (.var 1)) (.var 0) (Contextual.weaken (.var 0) (.var 1))) :=
    Contextual.Ty.weaken (Γ := .var 0) (A := .var 1) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  exact False.elim (by simp_all [prem])

def Ty.generic (hA : Ty (Ω := Ω) Γ A) : Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy A (Sigma.weaken Γ A)) (Sigma.generic Γ A) := by
  let prem : List (Contextual.Judgment (Fin 2)) := [Contextual.family  (.var 0) (.var 1)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (Contextual.extend (.var 0) (.var 1)) (Contextual.subTy (.var 1) (Contextual.weaken (.var 0) (.var 1))) (Contextual.generic (.var 0) (.var 1))) :=
    Contextual.Ty.generic (Γ := .var 0) (A := .var 1) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  exact False.elim (by simp_all [prem])

def Ty.substitute (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ) : Ty (Ω := Ω) Δ (Sigma.subTy A σ) := by
  let r : Rule Contextual.signature := {
    parameterCount := 4
    hypotheses := 2
    premise := ![Contextual.family  (.var 0) (.var 2), Contextual.substitution  (.var 1) (.var 0) (.var 3)]
    conclusion := (Contextual.family  (.var 1) (Contextual.subTy (.var 2) (.var 3))) }
  have dt : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Ty.substitute (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
  have cert : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain dt
  have applied := Derivation.instantiateRule (r := r.inl Sigma.extraSignature) cert ![Γ, Δ, A, σ] (Ω := Ω)
    (Fin.cases (by simpa [r, Rule.inl] using hA) (Fin.cases (by simpa [r, Rule.inl] using hσ) (fun i => Fin.elim0 i)))
  simpa [r, Rule.inl, Contextual.ordinaryApply, ordinaryApply] using applied

def Tm.substitute (ht : Tm (Ω := Ω) Γ A t) (hσ : Sub (Ω := Ω) Δ Γ σ) : Tm (Ω := Ω) Δ (Sigma.subTy A σ) (Sigma.subTm t σ) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.term  (.var 0) (.var 2) (.var 4), Contextual.substitution  (.var 1) (.var 0) (.var 3)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (.var 1) (Contextual.subTy (.var 2) (.var 3)) (Contextual.subTm (.var 4) (.var 3))) :=
    Contextual.Tm.substitute (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (t := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, A, σ, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using ht
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  exact False.elim (by simp_all [prem])

def Sub.comp (hσ : Sub (Ω := Ω) Δ Γ σ) (hτ : Sub (Ω := Ω) Θ Δ τ) : Sub (Ω := Ω) Θ Γ (Sigma.comp σ τ) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.substitution  (.var 1) (.var 0) (.var 3), Contextual.substitution  (.var 2) (.var 1) (.var 4)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 2) (.var 0) (Contextual.comp (.var 3) (.var 4))) :=
    Contextual.Sub.comp (Γ := .var 0) (Δ := .var 1) (Θ := .var 2) (σ := .var 3) (τ := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, Θ, σ, τ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hσ
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hτ
  exact False.elim (by simp_all [prem])

def Sub.pair (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ) (ht : Tm (Ω := Ω) Δ (Sigma.subTy A σ) t) :
    Sub (Ω := Ω) Δ (Sigma.extend Γ A) (Sigma.pairSub A σ t) := by
  let prem : List (Contextual.Judgment (Fin 5)) := [Contextual.family  (.var 0) (.var 2), Contextual.substitution  (.var 1) (.var 0) (.var 3), Contextual.term  (.var 1) (Contextual.subTy (.var 2) (.var 3)) (.var 4)]
  have dt : Derivation Contextual.theory prem (Contextual.substitution  (.var 1) (Contextual.extend (.var 0) (.var 2)) (Contextual.pair (.var 2) (.var 3) (.var 4))) :=
    Contextual.Sub.pair (Γ := .var 0) (Δ := .var 1) (A := .var 2) (σ := .var 3) (t := .var 4) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, A, σ, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using ht
  exact False.elim (by simp_all [prem])

def Ty.subComp (hA : Ty (Ω := Ω) Γ A) (hσ : Sub (Ω := Ω) Δ Γ σ) (hτ : Sub (Ω := Ω) Θ Δ τ) : Equal (Ω := Ω) (Sigma.subTy (Sigma.subTy A σ) τ) (Sigma.subTy A (Sigma.comp σ τ)) := by
  let prem : List (Contextual.Judgment (Fin 6)) := [Contextual.family  (.var 0) (.var 3), Contextual.substitution  (.var 1) (.var 0) (.var 4), Contextual.substitution  (.var 2) (.var 1) (.var 5)]
  have dt : Derivation Contextual.theory prem (Atom.eq  (Contextual.subTy (Contextual.subTy (.var 3) (.var 4)) (.var 5)) (Contextual.subTy (.var 3) (Contextual.comp (.var 4) (.var 5)))) :=
    Contextual.Ty.subComp (Γ := .var 0) (Δ := .var 1) (Θ := .var 2) (A := .var 3) (σ := .var 4) (τ := .var 5) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, Δ, Θ, A, σ, τ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hσ
  by_cases h2 : e = prem[2]
  · subst e
    simpa [prem] using hτ
  exact False.elim (by simp_all [prem])

def Tm.convert (ht : Tm (Ω := Ω) Γ A t) (e : Equal (Ω := Ω) A B) : Tm (Ω := Ω) Γ B t := by
  let prem : List (Contextual.Judgment (Fin 4)) := [Contextual.term  (.var 0) (.var 1) (.var 3), Atom.eq  (.var 1) (.var 2)]
  have dt : Derivation Contextual.theory prem (Contextual.term  (.var 0) (.var 2) (.var 3)) :=
    Contextual.Tm.convert (Γ := .var 0) (A := .var 1) (B := .var 2) (t := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ, A, B, t]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using ht
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using e
  exact False.elim (by simp_all [prem])

section Ordinary
@[local simp] private theorem inl_ordinaryAp (Γ A C x y p t : Contextual.Expression V) :
    (Contextual.ordinaryAp Γ A C x y p t).inl Sigma.extraSignature =
      ordinaryAp (Γ.inl Sigma.extraSignature) (A.inl Sigma.extraSignature) (C.inl Sigma.extraSignature)
        (x.inl Sigma.extraSignature) (y.inl Sigma.extraSignature) (p.inl Sigma.extraSignature) (t.inl Sigma.extraSignature) := by
  simp [Contextual.ordinaryAp, ordinaryAp, Contextual.ordinaryApMotive, ordinaryApMotive,
    Contextual.ordinaryApLeft, ordinaryApLeft, Contextual.ordinaryApBranch, ordinaryApBranch,
    Contextual.ordinaryApply, ordinaryApply]
@[local simp] private theorem subst_ordinaryAp {W : Type} (Γ A C x y p t : Expression V) (ρ : V → Expression W) :
    (ordinaryAp Γ A C x y p t).subst ρ =
      ordinaryAp (Γ.subst ρ) (A.subst ρ) (C.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) (t.subst ρ) := by
  simp [ordinaryAp, ordinaryApMotive, ordinaryApLeft, ordinaryApBranch, ordinaryApply]

def Tm.ordinaryAp
    (hC : Ty (Ω := Ω) Γ C)
    (ht : Tm (Ω := Ω) (Sigma.extend Γ A) (subTy C (Sigma.weaken Γ A)) t)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Tm (Ω := Ω) Γ (Sigma.identity C (ordinaryApply Γ A x t) (ordinaryApply Γ A y t))
      (Sigma.ordinaryAp Γ A C x y p t) := by
  let r : Rule Contextual.signature := {
    parameterCount := 7
    hypotheses := 5
    premise := ![Contextual.family (.var 0) (.var 2),
     Contextual.term (Contextual.extend (.var 0) (.var 1))
       (Contextual.subTy (.var 2) (Contextual.weaken (.var 0) (.var 1))) (.var 6),
     Contextual.term (.var 0) (.var 1) (.var 3),
     Contextual.term (.var 0) (.var 1) (.var 4),
     Contextual.term (.var 0) (Contextual.identity (.var 1) (.var 3) (.var 4)) (.var 5)]
    conclusion := (Contextual.term (.var 0)
        (Contextual.identity (.var 2)
          (Contextual.ordinaryApply (.var 0) (.var 1) (.var 3) (.var 6))
          (Contextual.ordinaryApply (.var 0) (.var 1) (.var 4) (.var 6)))
        (Contextual.ordinaryAp (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) }
  have dt : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Tm.ordinaryAp
      (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
      (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ])) (.hypothesis (by simp [r, List.ofFn_succ]))
  have cert : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain dt
  have applied := Derivation.instantiateRule (r := r.inl Sigma.extraSignature) cert ![Γ,A,C,x,y,p,t] (Ω := Ω)
    (Fin.cases (by simpa [r, Rule.inl] using hC) (Fin.cases (by simpa [r, Rule.inl] using ht) (Fin.cases (by simpa [r, Rule.inl] using hx) (Fin.cases (by simpa [r, Rule.inl] using hy) (Fin.cases (by simpa [r, Rule.inl] using hp) (fun i => Fin.elim0 i))))))
  simpa [r, Rule.inl, Contextual.ordinaryApply, ordinaryApply] using applied

end Ordinary

def Ty.pairEta (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ (Sigma.extend Γ A) σ) :
    Equal (Ω := Ω) (Sigma.pairSub A (comp (Sigma.weaken Γ A) σ) (subTm (Sigma.generic Γ A) σ)) σ := by
  let prem : List (Contextual.Judgment (Fin 4)) :=
    [Contextual.family (.var 0) (.var 1),
      Contextual.substitution (.var 2) (Contextual.extend (.var 0) (.var 1)) (.var 3)]
  have dt : Derivation Contextual.theory prem
      (.eq (Contextual.pair (.var 1) (Contextual.comp (Contextual.weaken (.var 0) (.var 1)) (.var 3))
        (Contextual.subTm (Contextual.generic (.var 0) (.var 1)) (.var 3))) (.var 3)) :=
    Contextual.Ty.pairEta (Γ := .var 0) (A := .var 1) (Δ := .var 2) (σ := .var 3) (.hypothesis (by simp [prem])) (.hypothesis (by simp [prem]))
  have lifted := fromContextual (Ω := Ω) dt ![Γ,A,Δ,σ]
  apply (by simpa using lifted)
  intro e he
  classical
  by_cases h0 : e = prem[0]
  · subst e
    simpa [prem] using hA
  by_cases h1 : e = prem[1]
  · subst e
    simpa [prem] using hs
  exact False.elim (by simp_all [prem])


def Tm.pathDef (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.path A x) (extend (extend Γ A) (Sigma.pathFamily Γ A x)) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term (.var 0) (.var 1) (.var 2)]
  have d := Contextual.Tm.pathDef (Ω := prem) (Γ := .var 0) (A := .var 1) (x := .var 2)
    (.hypothesis (by simp [prem]))
  have h := fromContextual (Ω := Ω) d ![Γ,A,x]
  apply (by simpa using h)
  intro e he
  have he' : e = Contextual.term (.var 0) (.var 1) (.var 2) := by simpa [prem] using he
  subst e
  simpa using hx

def Tm.rootDef (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (Sigma.root A x) (pairSub (Sigma.pathFamily Γ A x) (sectionSub Γ A x) (Sigma.reflexivity A x)) := by
  let prem : List (Contextual.Judgment (Fin 3)) := [Contextual.term (.var 0) (.var 1) (.var 2)]
  have d := Contextual.Tm.rootDef (Ω := prem) (Γ := .var 0) (A := .var 1) (x := .var 2)
    (.hypothesis (by simp [prem]))
  have h := fromContextual (Ω := Ω) d ![Γ,A,x]
  apply (by simpa using h)
  intro e he
  have he' : e = Contextual.term (.var 0) (.var 1) (.var 2) := by simpa [prem] using he
  subst e
  simpa using hx

def Tm.recontext {t : Expression V} (ht : Tm (Ω := Ω) Γ A t) (e : Equal (Ω := Ω) Γ Δ) :
    Tm (Ω := Ω) Δ A t :=
  Derivation.conversion (T := theory) (.inl (.inl DependentJudgments.Predicate.term))
    (Fin.cases e (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (fun i => nomatch i)))) ht

def Tm.pathFamily (hx : Tm (Ω := Ω) Γ A x) : Ty (Ω := Ω) (extend Γ A) (Sigma.pathFamily Γ A x) :=
  (hx.substitute hx.family.weaken).identity hx.family.generic

def Tm.pathFamilySection (hx : Tm (Ω := Ω) Γ A x) {y : Expression V} (hy : Tm (Ω := Ω) Γ A y) :
    Equal (Ω := Ω) (subTy (Sigma.pathFamily Γ A x) (sectionSub Γ A y)) (Sigma.identity A x y) :=
  ((hx.substitute hx.family.weaken).identitySub hx.family.generic hy.section).transitive
    (Equal.identity (hx.family.weakenSection hy) (hx.weakenSection hy) hy.sectionGeneric)


end SquareKit.Internal.DependentJudgments.Sigma

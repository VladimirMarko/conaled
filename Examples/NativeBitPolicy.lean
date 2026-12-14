import Examples.NativeBit
import Examples.FlagPacket
import SquareKit.DependentDoubleSubstitution

/-! A policy in a native judgment, its literal computation and observable branch order. -/
namespace SquareKit.NativeBit
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open Judgment FlagPacket

variable {S : Signature}

def policy (k b : Raw S V) : Policy → Raw S V
  | .keep => leaf k true
  | .zero => leaf k false
  | .ifSet y n => branch k b (policy k b y) (policy k b n)

theorem subst_policy (σ : V → Raw S W) (k b : Raw S V) (p : Policy) :
    Expr.subst σ (policy k b p) = policy (Expr.subst σ k) (Expr.subst σ b) p := by
  induction p <;> simp [policy, *]

theorem rename_policy (f : V → W) (k b : Raw S V) (p : Policy) :
    Expr.rename f (policy k b p) = policy (Expr.rename f k) (Expr.rename f b) p := by
  rw [← Expr.subst_vars, subst_policy, Expr.subst_vars, Expr.subst_vars]

private def combine (y n : Option Policy) : Option Policy := do
  return Policy.ifSet (← y) (← n)

private def node (S : Signature) : (s : (Sig S).Symbol) →
    (Fin ((Sig S).arity s) → Option Policy) → Option Policy
  | .inl _, _ => none
  | .inr i, args =>
    if i = 3 then some .zero else if i = 4 then some .keep
    else if h : i = 5 then
      combine (args ⟨2, by subst i; exact (by decide : 2 < 4)⟩)
        (args ⟨3, by subst i; exact (by decide : 3 < 4)⟩)
    else none

/-- Observe only branch structure. Success on arbitrary raw syntax does not
check the index, bit or typing premises. -/
def observe : {V : Type} → Raw S V → Option Policy
  | _, .var _ => none
  | _, .app s args => node S s (fun i => observe (args i))

theorem observe_policy (k b : Raw S V) (p : Policy) : observe (policy k b p) = some p := by
  induction p generalizing V with
  | keep | zero => rfl
  | ifSet y n hy hn =>
    change combine (observe (zero (policy k b y)))
      (observe (zero (policy k b n))) = some (.ifSet y n)
    unfold zero
    rw [rename_policy, rename_policy, hy, hn]
    rfl

def answer (v : Bool) : Policy → Bool
  | .keep => true
  | .zero => false
  | .ifSet y n => if v then answer v y else answer v n

variable {A : Base} {Γ : Context (Ext A) V} {k b : Raw A.old V}

def policyTyped (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (hb : Proof A (term Γ b bitTy)) (p : Policy) :
    Proof A (term Γ (policy k b p) (fiber A k)) := by
  match p with
  | .keep => exact leafTyped h hk true
  | .zero => exact leafTyped h hk false
  | .ifSet y n => exact branchTyped h hk hb (policyTyped h hk hb y) (policyTyped h hk hb n)

def result (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (v : Bool) (p : Policy) :
    Proof A (termEq Γ (policy k (literal v) p) (leaf k (answer v p)) (fiber A k)) := by
  match p with
  | .keep | .zero =>
    refine TypedSubstitution.rule (core A) (.termRefl Γ _ (fiber A k))
      (Fin.cases ?_ (fun i => Fin.elim0 i))
    exact leafTyped h hk _
  | .ifSet y n =>
    have eq := compute h hk (policyTyped h hk (literalTyped h v) y)
      (policyTyped h hk (literalTyped h v) n) v
    refine TypedSubstitution.rule (core A) (.termTrans Γ _ _ _ (fiber A k))
      (Fin.cases eq (Fin.cases ?_ (fun i => Fin.elim0 i)))
    cases v
    · exact result h hk false n
    · exact result h hk true y

def specialize {j : Judgment (Ext A)} (d : Proof A j) {Δ : Context (Ext A) W}
    {σ : j.Scope → Raw A.old W} (env : Env A j.context Δ σ) :
    Proof A ⟨_, Δ, j.form.subst σ⟩ :=
  Contextual.reindexClosed (localLaws A _) d Δ σ env

theorem twice_iff (j : Judgment (Ext A)) :
    Nonempty (DoubleSubstitution.Proof (table A) (fun _ => Empty) j) ↔ Nonempty (Proof A j) :=
  DoubleSubstitution.conservative (localLaws A _) (fun _ h => Empty.elim h)

theorem subst_weak (σ : V → Raw S W) (x : Raw S V) :
    Expr.subst (Expr.lift σ) (older x) = older (Expr.subst σ x) := by
  simp only [older, Expr.subst_rename, Expr.rename_subst, Function.comp_def, Expr.lift]

def unused (h : Proof A (ctx Γ)) (hk : Proof A (term Γ k (indexTy A)))
    (hb : Proof A (term Γ b bitTy)) (p : Policy)
    {C : Raw A.old V} (hc : Proof A (type Γ C)) {Δ : Context (Ext A) W}
    {σ : V → Raw A.old W} (env : Env A Γ Δ σ) :
    Proof A (term (Δ.extend (Expr.subst σ C))
      (policy (older (Expr.subst σ k)) (older (Expr.subst σ b)) p)
      (older (fiber A (Expr.subst σ k)))) := by
  have ext := TypedSubstitution.lift (core A) env C (specialize hc env)
  have wk := TypedSubstitution.weaken (core A) Γ C (.term (policy k b p) (fiber A k))
    h hc (policyTyped h hk hb p)
  have d := specialize (A := A) wk ext
  change Proof A (term _ (Expr.subst (Expr.lift σ) (older (policy k b p)))
    (Expr.subst (Expr.lift σ) (older (fiber A k)))) at d
  rw [subst_weak, subst_weak, subst_policy, DependentPairDeclarations.Terms.subst_B] at d
  unfold older at d
  rw [rename_policy] at d
  exact d

end SquareKit.NativeBit

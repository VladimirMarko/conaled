import Examples.UniformChoices

/-! Keep each binding as an equation over a fresh local. The typed program
already records the order and scope of every binding. -/
namespace SquareKit.NamedChoices
open FirstOrderCompiler GuardedChoices FlagPacket
open FirstOrderCompiler.Term (Sub)
variable {Γ Δ : Ctx}

namespace Program

def Shared : {G : Ctx} → Program G → Val Nat (context G) → Prop
  | _, .result _ b v, ρ => eval interpret v ρ < eval interpret b ρ
  | _, .bind v p, ρ => ∀ u : Nat, u = eval interpret v ρ → Shared p (ρ,u)
  | _, .take _ _ b v p, ρ =>
    ∀ u : Nat, u = eval interpret v ρ → u < eval interpret b ρ ∧ Shared p (ρ,u)

def trace : {G : Ctx} → Program G → Val Nat (context G) → Trace
  | _, .result pos b v, ρ =>
    let k := eval interpret b ρ
    let u := eval interpret v ρ
    if u < k then .ok ([],k,u) else .failed [] pos none k u
  | _, .bind v p, ρ => trace p (ρ,eval interpret v ρ)
  | _, .take pos name b v p, ρ =>
    let k := eval interpret b ρ
    let u := eval interpret v ρ
    if u < k then (trace p (ρ,u)).push (name,k,u) else .failed [] pos (some name) k u

theorem shared_iff (p : Program Γ) (s : Sub Prim Γ Δ) (ρ : Val Nat (context Δ)) :
    p.Shared (Sub.pull interpret s ρ) ↔ (requirements p s).Holds ρ := by
  induction p with
  | result => simp only [Shared, requirements, Plan.Holds, Sub.eval_substitution]
  | bind v p ih =>
    rw [Shared, requirements, ← ih, Sub.pull_pair, Sub.eval_substitution]
    simp only [forall_eq]
  | take pos name b v p ih =>
    rw [Shared, requirements, Plan.Holds, ← ih, Sub.pull_pair]
    simp only [Sub.eval_substitution, forall_eq]

theorem trace_eq (p : Program Γ) (s : Sub Prim Γ Δ) (ρ : Val Nat (context Δ)) :
    p.trace (Sub.pull interpret s ρ) = (requirements p s).inspect ρ := by
  induction p with
  | result => simp only [trace, requirements, Plan.inspect, Sub.eval_substitution]
  | bind v p ih =>
    rw [trace, requirements, ← ih, Sub.pull_pair, Sub.eval_substitution]
  | take pos name b v p ih =>
    simp only [trace, requirements, Plan.inspect, ← ih, Sub.pull_pair, Sub.eval_substitution]

end Program

def SharedConditions (src : List String) (domain : Nat → Prop) : Prop :=
  match parseFamily src with
  | .error _ => False
  | .ok p => ∀ n v, domain n → v < p.size n → p.body.Shared (((),n),v)

theorem shared_iff (src : List String) (domain : Nat → Prop) :
    Uniform src domain ↔ SharedConditions src domain := by
  rw [uniform_iff]
  unfold Conditions SharedConditions
  cases parseFamily src with
  | error => rfl
  | ok p =>
    simp only [Family.Obligations, ← Program.shared_iff, Sub.pull_ident]

def Family.trace (p : Family) (n v : Nat) : Trace := p.body.trace (((),n),v)

theorem Family.trace_eq (p : Family) (n v : Nat) : p.trace n v = p.inspect n v := by
  unfold trace inspect
  rw [← Program.trace_eq, Sub.pull_ident]

theorem Family.answer_iff (p : Family) (n : Nat) (v : Fin (p.size n)) (a : Answer) :
    p.trace n v.val = .ok a ↔ Judgment (p.input n v) p.body a := by
  rw [p.trace_eq, ← p.checked, ← p.replay]
  cases p.inspect n v.val with
  | ok => simp [Trace.forget]
  | failed _ _ name => cases name <;> simp [Trace.forget]

def SharedFailure (src : List String) (n v : Nat) (accepted : Slots)
    (pos : Nat) (name : Option String) (bound value : Nat) : Prop :=
  match parseFamily src with
  | .error _ => False
  | .ok p => v < p.size n ∧ p.trace n v = .failed accepted pos name bound value

theorem failure_iff (src : List String) (n v : Nat) (accepted : Slots)
    (pos : Nat) (name : Option String) (bound value : Nat) :
    SharedFailure src n v accepted pos name bound value ↔
      Counterexample src n v accepted pos name bound value := by
  unfold SharedFailure Counterexample
  cases parseFamily src with
  | error => rfl
  | ok p => simp only [Family.trace_eq]

end SquareKit.NamedChoices

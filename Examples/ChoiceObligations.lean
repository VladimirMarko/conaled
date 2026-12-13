import Examples.NamedChoices

/-! Substitute away the intermediate names, retaining one inequality
per choice and return. Analyze the same typed program as the machine. -/
namespace SquareKit.NamedChoices
open FirstOrderCompiler GuardedChoices FlagPacket
open FirstOrderCompiler.Term (Sub subst)

variable {Γ Δ : Ctx}

inductive Plan (Γ : Ctx) where
  | last (pos : Nat) (bound value : Expr Γ)
  | guard (pos : Nat) (name : String) (bound value : Expr Γ) (rest : Plan Γ)

/-- The substitution gives the contents of the current local slots
as expressions in the initial arguments. -/
def requirements : {G : Ctx} → Program G → Sub Prim G Δ → Plan Δ
  | _, .result pos b v, s => .last pos (subst s b) (subst s v)
  | _, .bind v p, s => requirements p (Sub.pair s (subst s v))
  | _, .take pos name b v p, s =>
    .guard pos name (subst s b) (subst s v) (requirements p (Sub.pair s (subst s v)))

abbrev Slots := List (String × Nat × Nat)

inductive Trace where
  | ok (answer : Answer)
  | failed (accepted : Slots) (pos : Nat) (name : Option String) (bound value : Nat)

def Trace.push (slot : String × Nat × Nat) : Trace → Trace
  | .ok (slots, last) => .ok (slot :: slots, last)
  | .failed slots pos name b v => .failed (slot :: slots) pos name b v

def Trace.forget : Trace → Except String Answer
  | .ok a => .ok a
  | .failed _ pos none b v => .error s!"token {pos}: {v} outside Fin {b}"
  | .failed _ pos (some n) b v => .error s!"token {pos}: {n} = {v} outside Fin {b}"

/-- A failed trace separates all legal earlier choices from the first
illegal one, even though the machine drops the prefix on error. -/
def Trace.Valid : Trace → Prop
  | .ok (slots, k, v) => (∀ s ∈ slots, s.2.2 < s.2.1) ∧ v < k
  | .failed slots _ _ k v => (∀ s ∈ slots, s.2.2 < s.2.1) ∧ k ≤ v

theorem Trace.Valid.push {t : Trace} (h : t.Valid) (n : String) {k v : Nat} (hv : v < k) :
    (t.push (n, k, v)).Valid := by
  cases t <;> simp_all [Trace.Valid, Trace.push] <;> exact h.1

namespace Plan

def inspect (ρ : Val Nat (context Γ)) : Plan Γ → Trace
  | .last pos b v =>
    let k := eval interpret b ρ
    let u := eval interpret v ρ
    if u < k then .ok ([], k, u) else .failed [] pos none k u
  | .guard pos n b v rest =>
    let k := eval interpret b ρ
    let u := eval interpret v ρ
    if u < k then (inspect ρ rest).push (n,k,u) else .failed [] pos (some n) k u

def Holds (ρ : Val Nat (context Γ)) : Plan Γ → Prop
  | .last _ b v => eval interpret v ρ < eval interpret b ρ
  | .guard _ _ b v rest => eval interpret v ρ < eval interpret b ρ ∧ Holds ρ rest

theorem valid (p : Plan Γ) (ρ : Val Nat (context Γ)) : (p.inspect ρ).Valid := by
  induction p with
  | last =>
    simp only [inspect]
    split <;> simp_all [Trace.Valid]
  | guard _ name _ _ _ ih =>
    simp only [inspect]
    split
    · exact ih.push name (by assumption)
    · simp_all [Trace.Valid]

end Plan

private theorem push_forget (t : Trace) (slot : String × Nat × Nat) :
    (t.push slot).forget = (do
      let (slots, last) ← t.forget
      pure (slot :: slots, last)) := by
  cases t with
  | ok a => rfl
  | failed _ _ name => cases name <;> rfl

theorem inspect_requirements (p : Program Γ) (s : Sub Prim Γ Δ)
    (ρ : Val Nat (context Δ)) :
    ((requirements p s).inspect ρ).forget = run (eval interpret) p (Sub.pull interpret s ρ) := by
  induction p with
  | result pos b v =>
    simp only [requirements, Plan.inspect, Sub.eval_substitution, run]
    split <;> rfl
  | bind v p ih =>
    rw [requirements, ih, Sub.pull_pair, Sub.eval_substitution]
    rfl
  | take pos name b v p ih =>
    simp only [requirements, Plan.inspect, Sub.eval_substitution, run]
    split
    · rw [push_forget, ih, Sub.pull_pair, Sub.eval_substitution]
    · rfl

theorem inspect_machine (p : Program Γ) (ρ : Val Nat (context Γ)) :
    ((requirements p Sub.ident).inspect ρ).forget = run machine p ρ := by
  rw [inspect_requirements, Sub.pull_ident, machine_eq]

theorem Plan.holds_iff (p : Plan Γ) (ρ : Val Nat (context Γ)) :
    p.Holds ρ ↔ ∃ out, p.inspect ρ = .ok out := by
  induction p with
  | last pos b v =>
    simp only [Holds, inspect]
    split <;> simp_all
  | guard pos name b v rest ih =>
    simp only [Holds, inspect, ih]
    split
    · cases rest.inspect ρ <;> simp_all [Trace.push]
    · simp_all

theorem admitted_iff (p : Program Γ) (ρ : Val Nat (context Γ)) :
    (requirements p Sub.ident).Holds ρ ↔ ∃ out, run machine p ρ = .ok out := by
  rw [Plan.holds_iff, ← inspect_machine]
  cases (requirements p Sub.ident).inspect ρ with
  | ok => simp [Trace.forget]
  | failed _ _ n => cases n <;> simp [Trace.forget]

end SquareKit.NamedChoices

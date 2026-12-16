import Applications.Stack.DemandCompiler
import Examples.CompactSupport

/-! Shared work, absent extensions and a sharp lower bound for instruction cost. -/

namespace FirstOrderCompiler.Support.Barrier
open Representation StackMachine Resources.FoldCompiler
open FirstOrderCompiler.Support.Demand

inductive Offer : Ty → Ty → Type where
  | point : Offer .unit (.prod .unit .unit)

def deny : Policy Offer := fun _ _ _ => false

def source : Term Offer [.unit] (.prod .unit .unit) := .prim .point .unit

theorem supported : check deny source = true := rfl

private theorem small {a : Ty} (v : Var [.unit] a) : a = .unit := by
  cases v with
  | here => rfl
  | there w => cases w

theorem short (t : Term (Allowed deny) Γ a) (e : Γ = [.unit]) (s : List Ty)
    (h : (compileCode t s).instructions < 9) : a = .unit := by
  induction t with
  | var v => cases e; exact small v
  | unit => rfl
  | pair t u =>
    have h₁ := at_least_one t s
    have h₂ := at_least_one u s
    unfold compileCode at h h₁ h₂
    erw [(uniform_compile unitMeaning t).pair_instructions (uniform_compile unitMeaning u) s] at h
    exact (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 7) h).elim
  | letE t u =>
    have h₁ := at_least_one t s
    have h₂ := at_least_one u s
    unfold compileCode at h h₁ h₂
    rw [instructions_letE] at h
    omega
  | fst t ih | snd t ih =>
    have p := ih e (by
      unfold compileCode at *
      erw [Program.instructions_append] at h
      omega)
    contradiction
  | prim p =>
    have : false = true := p.property
    contradiction

theorem sharp (u : Term (Allowed deny) [.unit] (.prod .unit .unit)) (s : List Ty) :
    (compileCode (compact deny source supported) s).instructions = 9 ∧
    9 ≤ (compileCode u s).instructions := by
  refine ⟨rfl, ?_⟩
  by_contra! h
  have := short u rfl s h
  contradiction

theorem unavoidable (u : Term (Allowed deny) [.unit] (.prod .unit .unit)) (s : List Ty) :
    (compileCode source s).instructions < (compileCode u s).instructions := by
  have c : (compileCode source s).instructions = 2 := rfl
  by_contra! h
  have := short u rfl s (by omega)
  contradiction

end FirstOrderCompiler.Support.Barrier

namespace FirstOrderCompiler.Support.Barrier
open Demand Representation StackMachine

theorem attained (s : List Ty) :
    (narrowCode deny source supported).extra = 7 ∧
    (compileCode (narrowCode deny source supported).code s).instructions = 9 ∧
    (compileCode (cleanup (compact deny source supported)).code s).instructions = 9 :=
  ⟨rfl, rfl, rfl⟩

def partialUse : Term Offer [.unit] .unit := .fst source

theorem selective :
    (narrowCode deny partialUse (by rfl)).extra = 0 ∧
    (narrowCode deny partialUse (by rfl)).code = .unit ∧
    (cleanup (compact deny partialUse (by rfl))).code = .unit :=
  ⟨rfl, rfl, rfl⟩

end FirstOrderCompiler.Support.Barrier

namespace FirstOrderCompiler.Support.Demand
open Representation StackMachine Resources.FoldCompiler

section Dead
open Deep

theorem gone (n : Nat) : (narrowCode policy (dead n) (by rfl)).code = .var .here := rfl

theorem gone_after (n : Nat) : (cleanup (kept n)).code = .var .here := rfl

theorem supplied (s : List Ty) (z : Stack Empty s) :
    run provider (compileCode (narrowCode policy consume (by rfl)).code s) (((), ()), z) =
      ((), z) := by
  obtain ⟨result, tail⟩ := executes policy s consume (recoded policy consume (by rfl))
    provider () z
  exact Prod.ext (Option.some.inj result.symm) tail

theorem matched (s : List Ty) (z : Stack Empty s) :
    run provider (compileCode (narrowCode policy consume (by rfl)).code s) (((), ()), z) =
    run provider (compileCode (cleanup (compact policy consume (by rfl))).code s) (((), ()), z) :=
  compare policy s consume (by rfl) provider () z

end Dead

section Counting
open Example

def tally (P : Ty → Ty → Type) {a b : Ty} (t : Term P [a] b) :=
  ((compileCode t []).instructions, bodyCost (fun _ => 1) t)

def readout (n : Nat) :=
  let t := withDead n
  let p := compact policy t (admitted n)
  let q := narrowCode policy t (admitted n)
  (n, tally _ t, tally _ p, tally _ q.code, tally _ (cleanup p).code, q.extra)

#eval [0, 1, 2, 4, 16, 64].map readout

end Counting

namespace Shared
abbrev Duo := Ty.prod .base .base

inductive Op : Ty → Ty → Type where
  | load : Op .unit Duo
  | missing : Op .unit .base
  | log : Op .unit .unit

def policy : Policy Op
  | _, _, .missing => false
  | _, _, _ => true

def sample : Term Op [.unit] Duo :=
  .letE (.pair (.prim .load .unit) (.prim .missing .unit))
    (.pair (.snd (.fst (.var .here))) (.fst (.fst (.var .here))))

def reduced : Term (Allowed policy) [.unit] Duo :=
  .letE (.prim ⟨.load, rfl⟩ .unit)
    (.pair (.snd (.var .here)) (.fst (.var .here)))

theorem narrowed : (narrowCode policy sample (by rfl)).code = reduced := rfl

theorem reduced_after : (cleanup (compact policy sample (by rfl))).code = reduced := rfl

theorem load_bound (s : List Ty) :
    Traversal.calls (compileCode reduced s) ≤ Traversal.calls (compileCode sample s) ∧
    (compileCode reduced s).instructions ≤
      (compileCode (compact policy sample (by rfl)) s).instructions := by
  constructor
  · rw [← narrowed]
    exact (narrowCode policy sample (by rfl)).dispatch s
  · rw [← reduced_after]
    exact cleanup_steps s _

theorem cost : tally _ sample = (31, 2) ∧
    tally _ (compact policy sample (by rfl)) = (30, 1) ∧ tally _ reduced = (20, 1) :=
  ⟨rfl, rfl, rfl⟩

def repeatLeft : Term Op [.unit] Duo :=
  .letE (.prim .load .unit) (.pair (.fst (.var .here)) (.fst (.var .here)))

theorem same_slot :
    (narrowCode policy repeatLeft (by rfl)).code =
      .letE (.prim ⟨.load, rfl⟩ .unit) (.pair (.fst (.var .here)) (.fst (.var .here))) := rfl

def logged : Term Op [.unit] .unit := .letE (.prim .log .unit) (.var (.there .here))

theorem changed_price :
    tally _ logged = (11, 1) ∧ tally _ (narrowCode policy logged (by rfl)).code = (1, 0) :=
  ⟨rfl, rfl⟩

theorem demanded_log :
    tally _ (narrowCode policy (show Term Op [.unit] .unit from .prim .log .unit) (by rfl)).code =
      (2, 1) := rfl

end Shared
end FirstOrderCompiler.Support.Demand

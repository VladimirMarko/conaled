import Examples.LanguagePacket
import SquareKit.FirstOrderContext

/-! An extension experiment over the existing first-order target. A program
retains an exact typed target tree as well as its chosen dependent result. -/
namespace SquareKit.OpenPacket
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet selected)

abbrev Env (Γ : Ctx) := Val Nat (context Γ)
abbrev Index (Γ : Ctx) := Term Op Γ .base
abbrev Target (Γ : Ctx) := Term Op Γ (.prod .base .base)

structure Program (Γ : Ctx) where
  meaning : Env Γ → Packet
  target : Target Γ
  correct : ∀ ρ, eval denote target ρ = fields (meaning ρ)

variable {Γ Δ : Ctx}

def standard (e : Index Γ) : Program Γ where
  meaning ρ := selected (eval denote e ρ)
  target := .letE (.prim .succ e) (.pair (.var .here) (.var .here))
  correct _ := rfl

example (e : Index [.base]) : (standard e).target = construct e := rfl

namespace Program

theorem ext {p q : Program Γ} (hm : ∀ ρ, p.meaning ρ = q.meaning ρ)
    (ht : p.target = q.target) : p = q := by
  cases p
  cases q
  congr
  exact funext hm

def reindex (p : Program Γ) (s : Term.Sub Op Γ Δ) : Program Δ where
  meaning ρ := p.meaning (Term.Sub.pull denote s ρ)
  target := Term.subst s p.target
  correct ρ := (Term.Sub.eval_substitution denote s p.target ρ).trans (p.correct _)

theorem execute (p : Program Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) p.target).code tail)
      (ρ, z) = (fields (p.meaning ρ), z) := by
  rw [StackMachine.compile_correct, p.correct]

def run (p : Program Γ) (ρ : Env Γ) : Option Packet :=
  recover (StackMachine.run denote
    ((compile (StackMachine.target Op denote) p.target).code []) (ρ, ())).1

theorem replay (p : Program Γ) (ρ : Env Γ) : p.run ρ = some (p.meaning ρ) := by
  unfold run
  rw [execute]
  exact recover_fields _

end Program

theorem standard_reindex (s : Term.Sub Op Γ Δ) (e : Index Γ) :
    (standard e).reindex s = standard (Term.subst s e) := by
  apply Program.ext
  · intro ρ
    exact congrArg selected (Term.Sub.eval_substitution denote s e ρ).symm
  · rfl

end SquareKit.OpenPacket

-- Added after the independent trials.
namespace SquareKit.OpenPacket.Program
open FirstOrderCompiler LanguagePacket
variable {Γ : Ctx}

/-- The selected packet is determined by the tree, including its finite element. -/
theorem eq_of_target_eq {p q : Program Γ} (h : p.target = q.target) : p = q := by
  refine Program.ext (fun ρ => ?_) h
  have eq := congrArg (fun t => recover (eval denote t ρ)) h
  rw [p.correct, q.correct, recover_fields, recover_fields] at eq
  exact Option.some.inj eq

end SquareKit.OpenPacket.Program

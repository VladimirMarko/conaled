import Examples.OpenPacket

namespace SquareKit.OpenPacket.Binder
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet)

variable {Γ Δ : Ctx}

/-- Bind an index once, retaining the binding even when the body ignores it. -/
def letIndex (e : Index Γ) (b : Program (.base :: Γ)) : Program Γ where
  meaning ρ := b.meaning (ρ, eval denote e ρ)
  target := .letE e b.target
  correct ρ := b.correct (ρ, eval denote e ρ)

theorem letIndex_reindex (s : Term.Sub Op Γ Δ) (e : Index Γ) (b : Program (.base :: Γ)) :
    (letIndex e b).reindex s =
      letIndex (Term.subst s e) (b.reindex (Term.liftSub s)) :=
  Program.eq_of_target_eq rfl

theorem letIndex_replay (e : Index Γ) (b : Program (.base :: Γ)) (ρ : Env Γ) :
    (letIndex e b).run ρ = some (b.meaning (ρ, eval denote e ρ)) :=
  Program.replay _ _

/-- Substitute x := twice y under let z := succ x. At y = 3, z is 7. -/
def doubleInput : Term.Sub Op [.base] [.base] :=
  Term.Sub.pair Term.Sub.terminal (.prim .twice (.var .here))

def next : Index [.base] := .prim .succ (.var .here)

example : ((letIndex next (standard (.var .here))).reindex doubleInput).run ((), 3) =
    some ⟨8, ⟨8, by decide⟩⟩ := by
  rw [letIndex_reindex, Program.replay]
  rfl

example : ((letIndex next (standard (.var (.there .here)))).reindex doubleInput).run ((), 3) =
    some ⟨7, ⟨7, by decide⟩⟩ := by
  rw [letIndex_reindex, Program.replay]
  rfl

/-- The input of twice stays free even under the unused binder. -/
example : ((letIndex next (standard (.var (.there .here)))).reindex doubleInput).target =
    .letE (.prim .succ (.prim .twice (.var .here)))
      (standard (.prim .twice (.var (.there .here)))).target := by
  rw [letIndex_reindex, standard_reindex]
  rfl

/-- Substitution alone implements the same meaning for all bodies. -/
theorem inline_meaning (e : Index Γ) (b : Program (.base :: Γ)) (ρ : Env Γ) :
    (b.reindex (Term.Sub.pair Term.Sub.ident e)).meaning ρ = (letIndex e b).meaning ρ := by
  change b.meaning (Term.Sub.pull denote (Term.Sub.pair Term.Sub.ident e) ρ) = _
  rw [Term.Sub.pull_pair, Term.Sub.pull_ident]
  rfl

/-- But inlining loses a visible let node even for a single use. -/
example :
    ((standard (Γ := [.base, .base]) (.var .here)).reindex
      (Term.Sub.pair Term.Sub.ident next)).target ≠
    (letIndex next (standard (.var .here))).target := by
  intro h
  cases h

namespace Direct

/-- A control using the same first-order machinery without the packet wrapper. -/
theorem reindex_target (s : Term.Sub Op Γ Δ) (e : Index Γ) (t : Target (.base :: Γ)) :
    Term.subst s (.letE e t) =
      .letE (Term.subst s e) (Term.subst (Term.liftSub s) t) := rfl

theorem reindex_meaning (s : Term.Sub Op Γ Δ) (e : Index Γ)
    (m : Env (.base :: Γ) → Packet) (ρ : Env Δ) :
    m (Term.Sub.pull denote s ρ, eval denote e (Term.Sub.pull denote s ρ)) =
      m (Term.Sub.pull denote (Term.liftSub s) (ρ, eval denote (Term.subst s e) ρ)) := by
  rw [Term.Sub.pull_lift, Term.Sub.eval_substitution]

theorem execute (e : Index Γ) (t : Target (.base :: Γ)) (m : Env (.base :: Γ) → Packet)
    (h : ∀ η, eval denote t η = fields (m η)) (ρ : Env Γ)
    {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote) (.letE e t)).code tail)
      (ρ, z) = (fields (m (ρ, eval denote e ρ)), z) := by
  rw [StackMachine.compile_correct]
  exact congrArg (fun v => (v, z)) (h (ρ, eval denote e ρ))

theorem replay (e : Index Γ) (t : Target (.base :: Γ)) (m : Env (.base :: Γ) → Packet)
    (h : ∀ η, eval denote t η = fields (m η)) (ρ : Env Γ) :
    recover (StackMachine.run denote
      ((compile (StackMachine.target Op denote) (.letE e t)).code []) (ρ, ())).1 =
    some (m (ρ, eval denote e ρ)) := by
  rw [execute e t m h]
  exact recover_fields _

end Direct
end SquareKit.OpenPacket.Binder

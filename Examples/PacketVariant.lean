import Examples.OpenPacket

namespace SquareKit.OpenPacket.Variant
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet)

variable {Γ Δ : Ctx}

def lastChoice (n : Nat) : Packet :=
  ⟨n + 1, Fin.last (n + 2)⟩

def lastPacket (e : Index Γ) : Program Γ where
  meaning ρ := lastChoice (eval denote e ρ)
  target := .letE (.prim .succ e) (.pair (.var .here) (.prim .succ (.var .here)))
  correct _ := rfl

theorem lastPacket_target (e : Index Γ) :
    (lastPacket e).target =
      .letE (.prim .succ e) (.pair (.var .here) (.prim .succ (.var .here))) := rfl

theorem execute_last (e : Index Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote)
      (lastPacket e).target).code tail) (ρ, z) =
      ((eval denote e ρ + 1, eval denote e ρ + 2), z) :=
  (lastPacket e).execute ρ z

example : (lastPacket (.var .here : Index [.base])).run ((), 0) =
    some ⟨1, ⟨2, by decide⟩⟩ := Program.replay _ _

theorem lastPacket_reindex (s : Term.Sub Op Γ Δ) (e : Index Γ) :
    (lastPacket e).reindex s = lastPacket (Term.subst s e) :=
  Program.eq_of_target_eq rfl

/-- Copying the index gets the bound right but always misses the chosen element. -/
theorem copy_fails (e : Index Γ) (ρ : Env Γ) :
    eval denote (standard e).target ρ ≠ fields (lastChoice (eval denote e ρ)) := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self (eval denote e ρ + 1)) (congrArg Prod.snd h)

/-- A direct proof without the program record, using exactly the same quotation. -/
theorem execute_direct (e : Index Γ) (ρ : Env Γ) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote)
      (.letE (.prim .succ e) (.pair (.var .here) (.prim .succ (.var .here))))).code tail)
      (ρ, z) = ((eval denote e ρ + 1, eval denote e ρ + 2), z) := by
  rw [StackMachine.compile_correct]
  rfl

/-- The host keeps control of its own branch. The extension receives just its argument. -/
inductive Intro (Γ : Ctx) where
  | host (e : Index Γ)
  | fresh (e : Index Γ)

def Intro.subst (s : Term.Sub Op Γ Δ) : Intro Γ → Intro Δ
  | .host e => .host (Term.subst s e)
  | .fresh e => .fresh (Term.subst s e)

def extend (rule : Index Γ → Program Γ) : Intro Γ → Program Γ
  | .host e => standard e
  | .fresh e => rule e

theorem preserves_host (rule : Index Γ → Program Γ) (e : Index Γ) :
    extend rule (.host e) = standard e := rfl

theorem extend_reindex (rule : ∀ {Ξ}, Index Ξ → Program Ξ)
    (stable : ∀ {Ξ Ψ} (s : Term.Sub Op Ξ Ψ) (e : Index Ξ),
      Term.subst s (rule e).target = (rule (Term.subst s e)).target)
    (s : Term.Sub Op Γ Δ) (t : Intro Γ) :
    (extend rule t).reindex s = extend rule (t.subst s) := by
  cases t with
  | host e => exact standard_reindex s e
  | fresh e => exact Program.eq_of_target_eq (stable s e)

example (s : Term.Sub Op Γ Δ) (t : Intro Γ) :
    (extend lastPacket t).reindex s = extend lastPacket (t.subst s) :=
  extend_reindex lastPacket (fun _ _ => rfl) s t

/-- Reassigning the old constructor still passes substitution and execution. -/
def overwrite : Intro Γ → Program Γ
  | .host e | .fresh e => lastPacket e

theorem overwrite_reindex (s : Term.Sub Op Γ Δ) (t : Intro Γ) :
    (overwrite t).reindex s = overwrite (t.subst s) := by
  cases t <;> exact lastPacket_reindex s _

theorem overwrite_fails (rule : Index Γ → Program Γ) (e : Index Γ) (ρ : Env Γ) :
    overwrite (.host e) ≠ extend rule (.host e) := by
  intro h
  exact copy_fails e ρ ((congrArg (fun p : Program Γ => eval denote p.target ρ)
    h.symm).trans ((overwrite (.host e)).correct ρ))

example : (overwrite (.host (.var .here : Index [.base]))).run ((), 0) =
    some ⟨1, ⟨2, by decide⟩⟩ := Program.replay _ _

example : (extend lastPacket (.host (.var .here : Index [.base]))).run ((), 0) =
    some ⟨1, ⟨1, by decide⟩⟩ := Program.replay _ _

/-- Inline the let for nonvariables. Each program still has exactly the desired meaning. -/
def inlineNonvar (e : Index Γ) : Program Γ :=
  if (match e with | .var _ => true | _ => false) then lastPacket e
  else
    { meaning := fun ρ => lastChoice (eval denote e ρ)
      target := .pair (.prim .succ e) (.prim .succ (.prim .succ e))
      correct := fun _ => rfl }

theorem inline_meaning (e : Index Γ) : (inlineNonvar e).meaning = (lastPacket e).meaning := by
  unfold inlineNonvar
  split <;> rfl

def bump : Term.Sub Op [.base] [.base] :=
  Term.Sub.pair Term.Sub.terminal (.prim .succ (.var .here))

theorem inline_fails :
    (inlineNonvar (.var .here : Index [.base])).reindex bump ≠
      inlineNonvar (Term.subst bump (.var .here)) := by
  intro h
  have ht := congrArg Program.target h
  change Term.letE _ _ = Term.pair _ _ at ht
  cases ht

example : ((extend lastPacket (.fresh (.var .here : Index [.base]))).reindex bump).run ((), 4) =
    some ⟨6, ⟨7, by decide⟩⟩ := Program.replay _ _

end SquareKit.OpenPacket.Variant

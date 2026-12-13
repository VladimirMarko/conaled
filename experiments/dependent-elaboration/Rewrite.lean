import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
set_option autoImplicit false
set_option warningAsError true
open CategoryTheory Bicategory

-- A deliberately local experiment. Leave successful rewrites to rw.
open Lean Elab Tactic in
local elab "try_subst " e:ident : tactic => withMainContext do
  let witness ← getFVarId e
  unless (← witness.getType).isAppOf ``Eq do
    throwError "expected a local equality"
  unless (← getMainTarget).containsFVar witness do
    throwError "the goal does not mention this witness"
  evalTactic (← `(tactic| ((fail_if_success rw [($e)]); subst $e; trace_state)))

variable {B : Type} [Bicategory B]
theorem checkedUnit {b : B} {u : b ⟶ b} (e : u = 𝟙 b) :
    (λ_ u).symm ≪≫ whiskerRightIso (eqToIso e).symm u =
      (ρ_ u).symm ≪≫ whiskerLeftIso u (eqToIso e).symm := by
  fail_if_success rw [e]
  fail_if_success generalize u = v
  try_subst e
  apply Iso.ext
  dsimp [whiskerRightIso, whiskerLeftIso]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact congrArg Iso.inv (Iso.ext unitors_equal)

example (m n : Nat) (e : m = n) : m + 1 = n + 1 := by
  fail_if_success try_subst e
  rw [e]

example (m n : Nat) (e : m + 1 = n + 1) :
    (Fin.cast e ⟨m, Nat.lt_succ_self m⟩).val = m := by
  fail_if_success subst e
  fail_if_success try_subst e
  rfl

example (m n : Nat) (_e : m = n) : True := by
  fail_if_success try_subst _e
  trivial

-- A dependent hypothesis must still give the result after substitution.
theorem checkedFin {m n k : Nat} (e : m = n) (i : Fin m) (h : i.val = k) :
    (Fin.cast e i).val = k := by
  fail_if_success rw [e]
  try_subst e
  exact h

example (n : Nat) (h : n = 0) : n = 0 := by
  fail_if_success try_subst n
  exact h

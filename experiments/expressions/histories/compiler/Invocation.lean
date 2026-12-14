import ClosureWork

namespace HistoryCost
open Branches HistoryClosures CategoricalCompiler
open HistoryCompiler (live)

theorem stored_live (d : Nat) (u : Slots (n+1) Γ) :
    sites (compile (rawTarget Op) (lower (live d) u)) = 2*d + 3 := by
  have variable_sites {Γ : Ctx} {a : Ty} (v : Var Γ a) :
      sites (compileVar (rawTarget Op) v) = 0 := by
    induction v with
    | here => rfl
    | there w ih => exact Nat.add_zero _ |>.trans ih
  induction d generalizing Γ n with
  | zero =>
    change 1 + (sites (compileVar (rawTarget Op) (u 0)) + (1 + 1)) = _
    rw [variable_sites]
  | succ d ih =>
    change 1 + ((1 + (sites (compileVar (rawTarget Op) (u 0)) +
      sites (compileVar (rawTarget Op) (u 0)))) +
      sites (compile (rawTarget Op) (lower (live d) (add u)))) = _
    rw [variable_sites, ih]
    omega

def stats (p : P n) (u : Slots n Γ) (ρ : Val Result (context Γ)) :=
  (eval (ops full) (lower p u) ρ).2

theorem live_dynamic (d : Nat) (u : Slots (n+1) Γ) (ρ : Val Result (context Γ))
    (v : Fin (n+1) → Bool) (h : Quiet ρ u v) :
    (stats (live d) u ρ).calls + 2 = 5 * 2^d ∧
    (stats (live d) u ρ).invokes + 2 = 2 * 2^d := by
  induction d generalizing Γ n with
  | zero =>
    unfold stats
    simp only [live, lower, eval, ops, h 0, pureArg, HistoryCompiler.singleton, switch, combine,
      List.foldl_cons, List.foldl_nil, Work.plus, single]
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    have a := ih (add u) _ _ (quiet_extend h (v 0))
    unfold stats at *
    simp only [live, lower, eval, ops, h 0, pureArg, HistoryCompiler.singleton, List.cons_append,
      List.nil_append, repeatBody, Work.plus, single, append, pow_succ] at *
    constructor <;> omega

theorem live_compiled (d : Nat) (v : Fin (n+1) → Bool) :
    (measureClosures full (live d) v).2.calls + 2 = 5 * 2^d ∧
    (measureClosures full (live d) v).2.invokes + 2 = 2 * 2^d := by
  have e : measureClosures full (live d) v =
      eval (ops full) (lower (live d) (args _)) (initial v) :=
    compile_sound (rawTarget Op) (rawSound (ops full)) _ _
  rw [e]
  exact live_dynamic d _ _ _ (quiet_initial v)

end HistoryCost

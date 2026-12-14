import Facts

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

theorem simplify_nodes (m : Policy) (p : P n) (a : Facts n) :
    nodes (simplify m p a) ≤ nodes p := by
  induction p with
  | branch i p q ih jh =>
    have := ih ((m.retain a).known i false)
    have := jh ((m.retain a).known i true)
    rw [simplify, nodes]
    split <;> first | omega | rw [nodes]; omega
  | seq p q ih jh =>
    simp only [simplify, nodes]
    exact Nat.add_le_add (Nat.add_le_add (ih _) (jh _)) (Nat.le_refl 1)
  | alt p q ih jh =>
    simp only [simplify, nodes]
    exact Nat.add_le_add (Nat.add_le_add (ih _) (jh _)) (Nat.le_refl 1)
  | _ => exact Nat.le_refl _

def reduce (m : Policy) (p : P n) := early (optimize (simplify m p .empty))

theorem reduce_correct (m : Policy) (e : Bool → List Bool) (loop : Mode) (p : P n)
    (v : Fin n → Bool) (s : List Ty) (z : Stack Runs s) :
    (HistoryBlocks.lower loop (reduce m p) s true).run e (env v, z) =
      (Branches.run e p v, z) := by
  rw [reduce, early_correct, (simplify_spec _ _ _ _ (Facts.fresh _)).1 e]

theorem reduce_size (m : Policy) (loop : Mode) (p : P n) (s : List Ty) :
    (HistoryBlocks.lower loop (reduce m p) s true).size ≤ 63 * nodes p :=
  (early_size _ _ _).trans (Nat.mul_le_mul_left _ (simplify_nodes m p _))

theorem cut (m : Policy) (d : Nat) : reduce m (impossible d) = .fail := by
  cases m <;> rfl

theorem cut_steps (m : Policy) (d : Nat) (v : Fin 2 → Bool) :
    (invoke full .remember (reduce m (impossible d)) v).2.steps = 2 := by
  rw [cut]
  rfl

end HistoryBlocks

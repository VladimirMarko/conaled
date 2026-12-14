import Filtered

namespace HistoryBlocks
open Branches

theorem choice_nodes (p q : P n) : nodes (choice p q) ≤ nodes p + nodes q + 1 := by
  unfold choice
  split <;> simp only [nodes] <;> omega

theorem prune_nodes (p : P n) (d : Mask) : nodes (prune p d).code ≤ 3 * nodes p := by
  induction p generalizing d with
  | fail => change 1 ≤ 3; decide
  | pure | emit =>
    simp only [prune, Slice.seed]
    split <;> (change 1 ≤ 3; decide)
  | read i =>
    cases d with
    | mk l r => cases l <;> cases r <;> (first | change 1 ≤ 3 | change 3 ≤ 3) <;> decide
  | alt p q ih jh =>
    apply (choice_nodes (prune p d).code (prune q d).code).trans
    rw [nodes]
    have := ih d
    have := jh d
    omega
  | branch i p q ih jh =>
    simp only [prune, Slice.test, nodes]
    have := ih d
    have := jh d
    omega
  | seq p q ih jh =>
    simp only [prune, Slice.follow]
    split
    · simp only [Slice.drop, nodes]
      omega
    · simp only [nodes]
      have := ih (prune q d).support
      have := jh d
      omega

theorem optimized_size (m : Mode) (p : P n) (s : List FirstOrderCompiler.Ty) :
    (lower m (optimize p) s true).size ≤ 63 * nodes p := by
  apply (bound m _ _).trans
  unfold optimize
  have := prune_nodes p .all
  omega

end HistoryBlocks

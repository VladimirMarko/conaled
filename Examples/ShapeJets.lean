import Applications.Parallel.HoleCounting
import Examples.ShuffleJets

/-! Counting marked product shapes recovers the shuffle product of monomial jets. -/
namespace Examples.ShapeJets
open Applications.Parallel Applications.Parallel.Holes Applications.AD.Jets
open Convolution.Shuffle Polynomial

theorem product_jet (A : Type) [Finite A] {α : Type*} (w : List α) (l r : Shape) :
    (Nat.card (Context A (.prod l r) w.length) : ℝ) =
      convolution (fun u => jet (X ^ l.size) u.length (Nat.card A))
        (fun u => jet (X ^ r.size) u.length (Nat.card A)) w := by
  rw [← ShuffleJets.jet_mul_shuffle, ← pow_add, count_derivative]
  rfl

private abbrev pair := Shape.prod .leaf .leaf
private def lr : Context Nat pair 2 := ⟨.inl (),.inr (),PUnit.unit,PUnit.unit⟩
private def rl : Context Nat pair 2 := ⟨.inr (),.inl (),PUnit.unit,PUnit.unit⟩

private theorem equal_payload :
    fill pair 2 lr (fun _ => 7) = fill pair 2 rl (fun _ => 7) ∧
    marks pair 2 lr ≠ marks pair 2 rl := by
  refine ⟨rfl, fun h => ?_⟩
  have : (Sum.inl () : Unit ⊕ Unit) = .inr () := congrArg Sigma.fst h
  contradiction

private theorem reversed : fill pair 2 rl [3,5].get = (5,3) := rfl

private theorem repeated_letters :
    List.ofFn (positionEquiv [7,7] (partition [7,7] .leaf .leaf rl).1) = [true,false] := by
  rw [← partition_positions]
  rfl

private theorem only_right :
    (partition [7] .empty .leaf (A := Nat) ⟨.inr (),PUnit.unit,PUnit.unit⟩).1 =
      (true,PUnit.unit) := rfl

private theorem zero_order (s : Shape) (x : s.Data Nat) : fill s 0 x Fin.elim0 = x := rfl

private theorem pair_orders : Nat.card (Context Empty pair 2) = 2 := by
  rw [Holes.count]
  rfl

private theorem excess : Nat.card (Context Bool pair 3) = 0 := by
  rw [Holes.count]
  simp [Shape.size]

end Examples.ShapeJets

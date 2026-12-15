import Applications.Incremental.WeightJoin

/-! Build balanced fragments from a list by threading the unused
suffix through two half-sized calls. -/
namespace Incremental.Cursor.Weight
open Tree
variable {A D : Type} (m : Layout A D)

structure Batch (A D : Type) where
  tree : Tree A D
  rest : List A
  copies : Nat

def consume : Nat → Nat → List A → Batch A D
  | _, 0, xs => ⟨.empty,xs,0⟩
  | _, 1, x :: xs => ⟨single m x,xs,0⟩
  | fuel+1, n+2, xs =>
    let half := (n+2)/2
    let a := consume fuel half xs
    let b := consume fuel (n+2-half) a.rest
    ⟨cat a.tree b.tree,b.rest,a.copies + b.copies + 1⟩
  | _, _, xs => ⟨.empty,xs,0⟩

theorem consume_spec (fuel n : Nat) (xs : List A) (bound : n ≤ fuel) (enough : n ≤ xs.length) :
    let z := consume m fuel n xs
    Balanced m z.tree ∧ z.tree.info.count = n ∧ z.tree.items ++ z.rest = xs ∧
      z.copies = n - 1 := by
  induction fuel generalizing n xs with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    exact ⟨.empty,rfl,rfl,rfl⟩
  | succ fuel ih =>
    match n, xs with
    | 0, xs => exact ⟨.empty,rfl,rfl,rfl⟩
    | 1, [] => contradiction
    | 1, x :: xs => exact ⟨.single x,rfl,rfl,rfl⟩
    | n+2, xs =>
      let half := (n+2)/2
      let a := consume m fuel half xs
      obtain ⟨ha,ca,ra,pa⟩ := ih half xs (by omega) (by omega)
      have len : half + a.rest.length = xs.length := by
        rw [← ca, ha.valid.correct.count, ← List.length_append, ra]
      obtain ⟨hb,cb,rb,pb⟩ := ih (n+2-half) a.rest (by omega) (by omega)
      rw [consume]
      refine ⟨.cat ha hb ?_, ?_, ?_, ?_⟩
      · rw [ca,cb]; unfold Close; omega
      · change a.tree.info.count + _ = _
        rw [ca,cb]; omega
      · change (a.tree.items ++ _) ++ _ = _
        rw [List.append_assoc, rb, ra]
      · dsimp only; rw [pa,pb]; omega

def build (xs : List A) := (consume m xs.length xs.length xs).tree

theorem build_spec (xs : List A) :
    Balanced m (build m xs) ∧ (build m xs).items = xs ∧
      (consume m xs.length xs.length xs).copies = xs.length - 1 := by
  obtain ⟨h,c,r,p⟩ := consume_spec m xs.length xs.length xs le_rfl le_rfl
  have len := congrArg List.length r
  rw [List.length_append, ← h.valid.correct.count, c] at len
  rw [List.eq_nil_of_length_eq_zero (Nat.add_left_cancel (len.trans (Nat.add_zero _).symm)),
    List.append_nil] at r
  exact ⟨h,r,p⟩

end Incremental.Cursor.Weight

import Examples.TheoryRelations

/-! A label contributes the rectangle of endpoints carrying it. -/
namespace SquareKit.FiniteTheory.Comparison

structure Groups (α : Type) (m n : Nat) where
  left : Fin m → List α
  right : Fin n → List α

namespace Groups
variable {α : Type} {m n : Nat} (g : Groups α m n)

def Shares (x : Fin m) (y : Fin n) : Prop := ∃ a ∈ g.left x, a ∈ g.right y

def grid [DecidableEq α] : Grid :=
  List.ofFn fun i : Fin (m*n) =>
    let p := finProdFinEquiv.symm i
    if (g.left p.1).any (g.right p.2).contains then 1 else 0

theorem length_grid [DecidableEq α] : g.grid.length = m*n := List.length_ofFn

theorem cell [DecidableEq α] (x : Fin m) (y : Fin n) :
    g.grid[x.val*n + y.val]?.getD 0 = 1 ↔ g.Shares x y := by
  let k := finProdFinEquiv (x,y)
  have h : x.val*n + y.val = k.val := by
    rw [finProdFinEquiv_apply_val]
    exact (Nat.add_comm _ _).trans (congrArg (y.val + ·) (Nat.mul_comm _ _))
  have b : k.val < g.grid.length := by rw [length_grid]; exact k.isLt
  rw [h, List.getElem?_eq_getElem b]
  unfold grid at b ⊢
  rw [List.getElem_ofFn]
  have inv : finProdFinEquiv.symm k = (x,y) := finProdFinEquiv.symm_apply_apply _
  simp only [Fin.eta, inv]
  simp [Shares, List.any_eq_true]

theorem edge_iff [DecidableEq α] (L R : Site) (d : Groups α (L.n+1) (R.n+1))
    (x : Value L.n) (y : Value R.n) :
    edge L R d.grid x y ↔ d.Shares x y := d.cell x y

/-- One fresh label per left endpoint suffices for any decidable relation. -/
def ofRelation (r : Fin m → Fin n → Prop) [DecidableRel r] : Groups (Fin m) m n where
  left x := [x]
  right y := (List.finRange m).filter fun x => decide (r x y)

theorem shares_iff (r : Fin m → Fin n → Prop) [DecidableRel r] (x : Fin m) (y : Fin n) :
    (ofRelation r).Shares x y ↔ r x y := by
  simp [ofRelation, Shares, List.mem_finRange]

end Groups
end SquareKit.FiniteTheory.Comparison

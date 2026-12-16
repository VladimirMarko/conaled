import PairIO

/-! Pick operations at the representation before seeing an authored state. -/
namespace PairViews

def agrees (xs ys : List (Nat × Nat)) : Bool := xs == ys

class Focus (α : Type) where
  read : α → Nat

instance left : Focus (Nat × Nat) := ⟨Prod.fst⟩

def fixed (p : Nat × Nat) := Focus.read p

end PairViews

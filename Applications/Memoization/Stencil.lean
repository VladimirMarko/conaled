/-! # Overlapping finite stencil updates

Each output combines two entries from the previous stage. Arbitrary
neighbour maps include periodic boundaries and coincident inputs.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Memoization.Stencil
universe u
variable {r : Nat} {α : Type u} (combine : α → α → α) (next : Fin r → Fin r)

def step (x : Fin r → α) (i : Fin r) : α := combine (x i) (x (next i))

def composed (x : Fin r → α) : Nat → Fin r → α
  | 0 => x
  | n+1 => step combine next (composed x n)

def stored (x : Fin r → α) : Nat → Vector α r
  | 0 => Vector.ofFn x
  | n+1 => Vector.ofFn (step combine next (stored x n).get)

theorem stored_eq (x : Fin r → α) (n : Nat) :
    (stored combine next x n).get = composed combine next x n := by
  induction n with
  | zero => funext i; simp [stored, composed, Vector.get]; rfl
  | succ n ih =>
    rw [stored, ih, composed]
    funext i
    simp [Vector.get]
    rfl

end Applications.Memoization.Stencil

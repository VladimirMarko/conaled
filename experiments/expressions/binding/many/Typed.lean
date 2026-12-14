import Sharp

namespace SelectionTrial.Many
open SquareKit.Internal.CoreSyntax

variable {n m : Nat}

/-- One input and its own bound proof per position, in source order. -/
def Telescope : Nat → Type
  | 0 => Nat
  | n+1 => (x : Nat) → x < 4 → Telescope n

def applyArgs : (n : Nat) → Telescope n → Input n → Nat
  | 0, f, _ => f
  | n+1, f, x => applyArgs n (f (x 0).val (x 0).isLt) (fun i => x i.succ)

theorem applyArgs_injective (n : Nat) : Function.Injective (@applyArgs n) := by
  induction n with
  | zero => exact fun _ _ h => congrFun h Fin.elim0
  | succ n ih =>
    intro f g h
    change (x : Nat) → x < 4 → Telescope n at f g
    funext a ha
    apply ih
    funext xs
    have r := congrFun h (Fin.cons (α := fun _ => Fin 4) ⟨a,ha⟩ xs)
    simpa only [applyArgs,Fin.cons_zero,Fin.cons_succ] using r

def replace (p : Pick n) (r : Fin n → Fin m) : Pick m := (r p.1,p.2)

theorem eval_replace (p : Pick n) (r : Fin n → Fin m) (x : Input m) :
    eval (replace p r) x = eval p (x ∘ r) := rfl

theorem weaken (p : Pick n) (x : Input (n+1)) :
    eval (replace p Fin.castSucc) x = eval p (fun i => x i.castSucc) := rfl

def nest (bind : Expr → Expr → Expr) : Nat → Expr → Expr
  | 0, b => b
  | n+1, b => bind number (bind valid (nest bind n b))

/-- The most recent proof is slot zero. Each subsequent pair adds two slots. -/
def index (a : Fin n) := 2 * (n - 1 - a.val)

theorem appended (a : Fin n) :
    selected (index a.castSucc) = (selected (index a)).shift.shift := by
  have s : index a.castSucc = index a + 2 := by
    simp only [index,Fin.val_castSucc]
    omega
  rw [s]
  rfl

/-- Substitute one outer number and proof together under a fresh pair. -/
def pairSub (j : Nat) : Nat → Expr
  | 0 => .bvar j
  | 1 => .bvar (j+1)
  | k+2 => .bvar k

theorem under_pair (a : Fin n) :
    (nest .lam 1 (selected 2)).subst (pairSub (index a)) =
      nest .lam 1 (selected (index a.castSucc)) := by
  rw [appended]
  rfl

end SelectionTrial.Many

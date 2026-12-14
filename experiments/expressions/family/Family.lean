import Examples.ScopeLibrary

namespace ScopedFamily
open SquareKit.Author

/-- One call to the body with a computed argument replaces the newest
slot. A repeated call starts with the same outer assignment. -/
inductive Recipe where
  | seed
  | body (arg : Recipe)
  | pair (left right : Recipe)
  deriving DecidableEq

def Recipe.eval (op : A → A → A) (s : A) (b : A → A) : Recipe → A
  | .seed => s
  | .body r => b (eval op s b r)
  | .pair l r => op (eval op s b l) (eval op s b r)

variable {A B : Type} (R : A → B → Prop) (f : A → A → A) (g : B → B → B)
  (mul : ∀ {x y z w}, R x y → R z w → R (f x z) (g y w))
include mul

theorem Recipe.related (r : Recipe) {s t} {b : A → A} {c : B → B}
    (seed : R s t) (body : ∀ {x y}, R x y → R (b x) (c y)) :
    R (r.eval f s b) (r.eval g t c) := by
  induction r with
  | seed => exact seed
  | body _ h => exact body h
  | pair _ _ h k => exact mul h k

def Slot : Nat → Type
  | 0 => Bool
  | n+1 => Option (Slot n)

/-- Keep weakening explicit. A single weakening of an entire subtree and
a weakening at each leaf can have different installed representations. -/
inductive Tree : Nat → Type where
  | input (i : Bool) : Tree 0
  | here : Tree (n+1)
  | outer (t : Tree n) : Tree (n+1)
  | cat (l r : Tree n) : Tree n
  | bind (p : Tree n) (b : Tree (n+1)) : Tree n

def extend (u : Slot n → A) (a : A) : Slot (n+1) → A :=
  fun i => Option.elim i a u

def Tree.read (r : Recipe) (op : A → A → A) :
    {n : Nat} → (Slot n → A) → Tree n → A
  | _, u, .input i => u i
  | _, u, .here => u none
  | _, u, .outer t => read r op (fun i => u (some i)) t
  | _, u, .cat l t => op (read r op u l) (read r op u t)
  | _, u, .bind p b => r.eval op (read r op u p) (fun a => read r op (extend u a) b)

theorem Tree.related (r : Recipe) (t : Tree n) (u : Slot n → A) (v : Slot n → B)
    (h : ∀ i, R (u i) (v i)) : R (t.read r f u) (t.read r g v) := by
  induction t with
  | input i => exact h i
  | here => exact h none
  | outer t ih => exact ih _ _ (fun i => h (some i))
  | cat _ _ ih jh => exact mul (ih u v h) (jh u v h)
  | bind p b ih jh =>
    apply Recipe.related R f g mul r (ih u v h)
    intro x y k
    apply jh
    intro i
    change Option _ at i
    cases i with
    | none => exact k
    | some j => exact h j

omit mul

structure Plan where
  program : Tree 0
  action : Recipe

def Plan.value (p : Plan) (op : A → A → A) (x y : A) :=
  Tree.read (n := 0) p.action op (fun (i : Bool) => if i then y else x) p.program

def Plan.code (p : Plan) :=
  p.value (binaryCall binarySig 0 declared) (firstArg binarySig) (secondArg binarySig)

theorem Plan.executes (p : Plan) (op : A → A → A) (s : Tail) (x y : A)
    (z : StackMachine.Stack A s) :
    binaryRun A op s p.code x y z = (p.value op x y, z) := by
  rw [SquareKit.Author.executes]
  apply congrArg (fun a => (a,z))
  exact Tree.related (fun c a => binaryValue A op c x y = a)
    (binaryCall binarySig 0 declared) op (fun h k => congrArg₂ op h k)
    p.action p.program _ _ (by intro i; change Bool at i; cases i <;> rfl)

end ScopedFamily

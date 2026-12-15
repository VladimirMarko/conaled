import Lower

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation
variable {S A : Type} {n : S → Nat}

def localFold (h : A → (A → A) → A) (f : A → A → A) (x y : A) (t : user_Term) :=
  meaningOf user_language A (user_localAction A h f x)
    Letter (fun i => byBit A i x y) t

theorem compiled (p : Recipe n) (f : A → A → A) (d : Ops n A)
    (h : A → (A → A) → A) (eq : ∀ s b, asHandler p A f d s b = h s b)
    (x y : A) (t : user_Term) (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (supply f d)
      ((compile (StackMachine.target _ (supply f d)) (emit (asHandler p) t)).code s)
      (((), x, y), z) = (localFold h f x y t, z) := by
  rw [correct _ (lawful p), ← funext (fun u => funext (eq u))]
  rfl

abbrev R := Recipe user_profile

def tri : R :=
  let x : R := .var .here
  let j (a b : R) : R := .prim .join (.pair a b)
  .prim .body (.prim (.call blue) (.pair (j x (j x x)) .unit))

def lawFamily (f : A → A → A) (d : Ops user_profile A)
    (assoc : ∀ x y z, f (f x y) z = f x (f y z))
    (right : ∀ x, f x (d red Fin.elim0) = x)
    (s : A) (b : A → A) :
    {u : A // u = b (d blue (fun _ => f (f (f s s) s) (d red Fin.elim0))) ∧
      u = b (d blue (fun _ => f s (f s s)))} :=
  ⟨user_request A f d (d red Fin.elim0) assoc right s b, rfl,
    user_agrees A f d (d red Fin.elim0) assoc right s b⟩

theorem realize_tri (f : A → A → A) (d : Ops user_profile A)
    (assoc : ∀ x y z, f (f x y) z = f x (f y z))
    (right : ∀ x, f x (d red Fin.elim0) = x)
    (s : A) (b : A → A) :
    asHandler tri A f d s b = (lawFamily f d assoc right s b).val := by
  refine Eq.trans ?_ (lawFamily f d assoc right s b).property.2.symm
  apply congrArg b
  apply congrArg (d blue)
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

def triple (x : Word) := snoc (appendWord (appendWord (appendWord x x) x) []) blue

theorem nested (x y : Word) (s : Tail) (z : StackOf s) :
    StackMachine.run (supply (n := user_profile) appendWord user_taggedOps)
      ((compile (StackMachine.target _ (supply (n := user_profile) appendWord user_taggedOps))
        (emit (asHandler tri) user_capture)).code s)
      (((), x, y), z) = (appendWord (triple y) (triple x), z) :=
  compiled tri appendWord user_taggedOps _
    (realize_tri appendWord user_taggedOps List.append_assoc List.append_nil)
    x y user_capture s z

example : appendWord (triple [red]) (triple []) ≠ appendWord (triple []) (triple [red]) := by decide
end Capability

import Order

/-! Read an ordered supply exactly once, from left to right. The gate is
binary and has no access to the remaining supply. -/
namespace Segment
namespace Wiring

variable {X : Type}

def takeOne : List X → Option (X × List X)
  | [] => none
  | x :: xs => some (x,xs)

def consume (op : X → X → X) : Expr → List X → Option (X × List X)
  | .app l r, xs => do
    let (a,ys) ← consume op l xs
    let (b,zs) ← consume op r ys
    return (op a b,zs)
  | _, xs => takeOne xs

def ports (e : Expr) (x y z : X) := e.fold (· ++ ·) [x] [y] [z]

theorem fitted (op : X → X → X) (e : Expr) (x y z : X) (rest : List X) :
    consume op e (ports e x y z ++ rest) = some (e.fold op x y z,rest) := by
  unfold ports
  induction e generalizing rest with
  | app l r hl hr =>
    simp only [consume, Expr.fold, List.append_assoc, hl, Option.bind_eq_bind, Option.bind_some, hr]
    rfl
  | _ => rfl

/-- A route is supplied independently of the binary operation. -/
def Fits (e : Expr) (route : (A : Type) → A → A → A → List A) :=
  ∀ {A : Type} (x y z : A), route A x y z = ports e x y z

theorem run {e : Expr} {route : (A : Type) → A → A → A → List A}
    (h : Fits e route) (s x y z : Word) (rest : List (Summary s)) :
    consume (carry s) e (route _ (read s x) (read s y) (read s z) ++ rest) =
      some (read s (e.word x y z), rest) := by
  rw [h (read s x) (read s y) (read s z), fitted, ← Expr.square]
  rfl

def straight (A : Type) (x y z : A) := [x,y,z]
def twice (A : Type) (x y z : A) := [x,y,y,z]
def skipMiddle (A : Type) (x _ z : A) := [x,z]
def rotate (A : Type) (x y z : A) := [z,x,y]

def once : Expr := .app .a (.app .b .c)
def repeated : Expr := .app .a (.app .b (.app .b .c))
def dropped : Expr := .app .a .c
def changed : Expr := .app .c (.app .a .b)

theorem admitted : Fits once straight ∧ Fits repeated twice ∧
    Fits dropped skipMiddle ∧ Fits changed rotate :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem refused : ¬Fits repeated straight ∧ ¬Fits dropped straight ∧ ¬Fits changed straight :=
  ⟨fun h => by have := h 0 1 2; contradiction,
   fun h => by have := h 0 1 2; contradiction,
   fun h => by have := h 0 1 2; contradiction⟩

theorem ordered (s x y z : Word) (rest : List (Summary s)) :
    consume (carry s) once ([read s x, read s y, read s z] ++ rest) =
      some (read s (once.word x y z),rest) :=
  run admitted.1 s x y z rest

theorem stack_copies : "DUP" ∈ forward.listing once := by decide

end Wiring
end Segment

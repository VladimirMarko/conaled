import Examples.QueueLibrary
import Applications.Stack.WordCode

/-! Products, word operations and a first-order target for expression authors. -/

namespace SquareKit.Author

abbrev Large := Type 1
abbrev Product := Prod.{0,0}
def make (A B : Type) (x : A) (y : B) : Product A B := (x,y)
def left (A B : Type) (z : Product A B) : A := z.1
def right (A B : Type) (z : Product A B) : B := z.2
def byBit (A : Type) (b : Letter) (r u : A) : A := cond b u r

theorem bitcases (P : Letter → Prop) (r : P red) (u : P blue) : ∀ i, P i
  | false => r
  | true => u

theorem chain (A : Type) (x y z : A) (h : x = y) (k : y = z) : x = z := h.trans k
theorem congruence (A B : Type) (f : A → B) (x y : A) (h : x = y) : f x = f y := congrArg f h
theorem components (A B : Type) (x y : Product A B) (l : x.1 = y.1) (r : x.2 = y.2) :
    x = y := Prod.ext l r

def appendWord (x y : Word) := x ++ y
def snoc (x : Word) (i : Letter) := x ++ [i]
theorem unwind (x y : Word) (i : Letter) : appendWord x (snoc y i) = snoc (appendWord x y) i := by
  simp [snoc,appendWord]
theorem clean (x : Word) : appendWord x emptyWord = x := List.append_nil x

open FirstOrderCompiler StackMachine.WordCode

def times (a b : Ty) : Ty := .prod a b
abbrev DataOf (a : Ty) := Val Word a
abbrev Build (env a : Ty) := Term (Mark Letter) [env] a
def variableAt (env : Ty) : Build env env := .var .here
def leftOf (env a b : Ty) (t : Build env (times a b)) : Build env a := .fst t
def rightOf (env a b : Ty) (t : Build env (times a b)) : Build env b := .snd t
def assemble (env a b : Ty) (t : Build env a) (u : Build env b) : Build env (times a b) :=
  .pair t u
def extendWord (env : Ty) (w : Word) (t : Build env .base) : Build env .base := emit w t
def evalAt (env a : Ty) (t : Build env a) (d : DataOf env) : DataOf a :=
  eval meaning t ((),d)

theorem extension (env : Ty) (w : Word) (t : Build env .base) (d : DataOf env) :
    evalAt env .base (extendWord env w t) d = appendWord (evalAt env .base t d) w :=
  emit_eq w t ((),d)

abbrev Tail := List Ty
def singleTail : Tail := [.base]
abbrev StackOf (s : Tail) := StackMachine.Stack Word s
def pushTail (w : Word) : StackOf singleTail := (w,())
def stack (env a : Ty) (s : Tail) (t : Build env a) (d : DataOf env) (z : StackOf s) :
    Product (DataOf a) (StackOf s) :=
  StackMachine.WordCode.execute t ((),d) z

theorem execution (env a : Ty) (s : Tail) (t : Build env a) (d : DataOf env) (z : StackOf s) :
    stack env a s t d z = make (DataOf a) (StackOf s) (evalAt env a t d) z :=
  StackMachine.WordCode.execute_eq t ((),d) z

def reverseWord (w : Word) := w.reverse

theorem turn (x : Word) (i : Letter) :
    reverseWord (appendWord (snoc emptyWord i) x) = snoc (reverseWord x) i := by
  simp [reverseWord,appendWord,emptyWord,snoc]

theorem unsnoc (x y : Word) (i j : Letter) (h : snoc x i = snoc y j) :
    make Word Letter x i = make Word Letter y j := by
  obtain ⟨a,b⟩ := List.append_inj' h rfl
  exact Prod.ext a (List.singleton_inj.mp b)

end SquareKit.Author

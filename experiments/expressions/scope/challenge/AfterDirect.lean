import Examples.ScopeLibrary

/-! Direct control. A binder extends the variable type by one.
The only shared implementation with the author file is the target. -/
namespace ScopedWords
open SquareKit.Author

inductive Tree : Type → Type 1 where
  | var (i : V) : Tree V
  | join (l r : Tree V) : Tree V
  | bind (p : Tree V) (b : Tree (Option V)) : Tree V

def push (u : V → A) (a : A) : Option V → A
  | none => a
  | some i => u i

def read (f : A → A → A) : {V : Type} → (V → A) → Tree V → A
  | _, u, .var i => u i
  | _, u, .join l r => f (read f u l) (read f u r)
  | _, u, .bind p b =>
    let first := read f (push u (read f u p)) b
    f first (read f (push u first) b)

def call := binaryCall binarySig 0 declared
def slots (i : Bool) := if i then secondArg binarySig else firstArg binarySig
def input (x y : Word) (i : Bool) := if i then y else x

def lower (p : Tree Bool) := read call slots p
def direct (p : Tree Bool) (x y : Word) := read appendWord (input x y) p

theorem simulation (x y : Word) (p : Tree V) (u : V → BinaryCode) (v : V → Word)
    (h : ∀ i, binaryValue Word appendWord (u i) x y = v i) :
    binaryValue Word appendWord (read call u p) x y = read appendWord v p := by
  induction p with
  | var i => exact h i
  | join l r ih jh =>
    exact congrArg₂ appendWord (ih u v h) (jh u v h)
  | bind p b ih jh =>
    have step (a : BinaryCode) (w : Word) (ha : binaryValue Word appendWord a x y = w) :
        binaryValue Word appendWord (read call (push u a) b) x y =
          read appendWord (push v w) b := by
      apply jh
      rintro (_|i)
      · exact ha
      · exact h i
    have first := step _ _ (ih u v h)
    exact congrArg₂ appendWord first (step _ _ first)

def run (p : Tree Bool) (s : Tail) (x y : Word) (z : StackOf s) :=
  binaryRun Word appendWord s (lower p) x y z

theorem verified (p : Tree Bool) (s : Tail) (x y : Word) (z : StackOf s) :
    run p s x y z = (direct p x y,z) := by
  unfold run lower direct
  rw [executes, simulation x y p slots (input x y) (by intro i; cases i <;> rfl)]

def sample : Tree Bool :=
  .bind (.var false)
    (.bind (.var (some true)) (.join (.var none) (.var (some none))))

/-- The inner local emits both results of appending the fixed outer word. -/
def inner (t y : Word) : Word := (y ++ t) ++ ((y ++ t) ++ t)

def answer (x y : Word) : Word :=
  let first := inner x y
  first ++ inner first y

theorem checked (s : Tail) (x y : Word) (z : StackOf s) :
    run sample s x y z = (answer x y, z) :=
  verified sample s x y z

def swapped (x y : Word) : Word :=
  let first := inner x y
  inner first y ++ first

theorem hidden : answer [false] [false] = swapped [false] [false] := rfl

theorem visible : answer [false] [true] ≠ swapped [false] [true] := by decide

end ScopedWords

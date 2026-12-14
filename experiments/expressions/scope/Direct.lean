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
  | _, u, .bind p b => read f (push u (read f u p)) b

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
    apply jh
    rintro (_|i)
    · exact ih u v h
    · exact h i

def run (p : Tree Bool) (s : Tail) (x y : Word) (z : StackOf s) :=
  binaryRun Word appendWord s (lower p) x y z

theorem verified (p : Tree Bool) (s : Tail) (x y : Word) (z : StackOf s) :
    run p s x y z = (direct p x y,z) := by
  unfold run lower direct
  rw [executes, simulation x y p slots (input x y) (by intro i; cases i <;> rfl)]

def sample : Tree Bool :=
  .bind (.join (.var false) (.var true))
    (.bind (.join (.var none) (.var (some false)))
      (.join (.var none) (.var (some none))))

theorem checked (s : Tail) (x y : Word) (z : StackOf s) :
    run sample s x y z = (((x ++ y) ++ x) ++ (x ++ y), z) :=
  verified sample s x y z

end ScopedWords

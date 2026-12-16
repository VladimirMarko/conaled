import Quotes

namespace Quotes
open Starter SquareKit.Author

def mix {V : Type} (a b : Term V) : Term V :=
  .app .mix (Fin.cases (beneath sig V 0 a) (fun _ => beneath sig V 0 b))

def unpack {V : Type} (a : Term V) (b : Term (Extended 2 V)) : Term V :=
  .app .unpack (Fin.cases (beneath sig V 0 a) (Fin.cases b (fun i => Fin.elim0 i)))

def quote {V : Type} (x : Term V) (u : Term (Extended 1 V)) (v : Term (Extended 2 V)) : Term V :=
  .app .quote (Fin.cases (beneath sig V 0 x) (Fin.cases u (Fin.cases v (fun i => Fin.elim0 i))))

def selected : Term Bool :=
  quote (.var false)
    (mix (.var (.inr true)) (.var (.inl 0)))
    (unpack (mix (.var (.inl 1)) (.var (.inr true)))
      (mix (.var (.inr (.inl 0))) (mix (.var (.inl 1)) (.var (.inl 0)))))

abbrev Pair := Word × Word

def lengths (p : Pair) (v : Bool) := if v then p.2.length else p.1.length

def execute (p : Pair) := List.replicate (run (lengths p) selected) true

def formula (x y : Nat) :=
  let a := x + 1
  let c := x + 2
  let d := x
  let m := 2 * d + y
  let h := m / 2
  let b := m % 2
  2 * (2 * y + a) + (2 * c + (2 * b + h))

def expected (p : Pair) (w : Word) :=
  w = List.replicate (formula p.1.length p.2.length) true

theorem checked (p : Pair) : expected p (execute p) := by
  unfold execute
  rw [agree]
  rfl

def entry : AuthorProject.Entry Pair Word :=
  ⟨execute, expected, checked, parsePair, display⟩

theorem installed (p : Pair) :
    entry.execute p = List.replicate (formula p.1.length p.2.length) true :=
  entry.correct p

end Quotes

def main := AuthorProject.run Quotes.entry

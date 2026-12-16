import Law
namespace Registers
open Starter SquareKit.Author

def mix {V : Type} (a b : Term V) : Term V :=
  .app .mix (Fin.cases (beneath sig V 0 a) (fun _ => beneath sig V 0 b))

def unpack {V : Type} (a : Term V) (b : Term (Extended 2 V)) : Term V :=
  .app .unpack (Fin.cases (beneath sig V 0 a) (Fin.cases b (fun i => Fin.elim0 i)))

def select (q r : Fin 2) : Term Bool :=
  unpack (.var false) <|
    unpack (mix (.var (.inl q)) (.var (.inr true))) <|
      mix (mix (.var (.inl 0)) (.var (.inr (.inl r))))
        (mix (.var (.inl 1)) (mix (.var (.inr (.inl q))) (.var (.inr (.inr true)))))

abbrev Pair := Word × Word

def lengths (p : Pair) (v : Bool) := if v then p.2.length else p.1.length

def execute (p : Pair) := List.replicate (run (lengths p) (select 0 1)) true

def formula (x y : Nat) :=
  let q := x / 2
  let r := x % 2
  let a := 2 * q + y
  let h := a / 2
  let b := a % 2
  2 * (2 * h + r) + (2 * b + a)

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

end Registers

def main := AuthorProject.run Registers.entry

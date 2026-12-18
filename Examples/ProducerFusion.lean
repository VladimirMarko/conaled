import SquareKit.ProducerFusion
import SquareKit.ListFoldCompiler

namespace Examples.ProducerFusion
open SquareKit.ProducerFusion

def even (x : Nat) := x % 2 == 0
def digit (s x : Nat) := 10 * s + x

theorem ordered_digits (xs : List Nat) :
    (fused Nat.succ even digit 0 xs).1 = (values Nat.succ even xs).foldl digit 0 := by
  rw [← (compare_runs Nat.succ even digit 0 xs).1, stored_exact]

example : stored Nat.succ even digit 0 [] = (0, ⟨0,1,1,0⟩) := rfl
example : fused Nat.succ even digit 0 [0,2] = (0, ⟨0,3,3,4⟩) := rfl
example : stored Nat.succ even digit 0 [1,3,1,2,5] = (2426, ⟨9,6,15,14⟩) := rfl
example : fused Nat.succ even digit 0 [1,3,1,2,5] = (2426, ⟨0,6,6,14⟩) := rfl
example : fused Nat.succ even digit 0 [] = (0, ⟨0,1,1,0⟩) := rfl
example : stored Nat.succ even digit 0 [0,2] = (0, ⟨2,3,5,4⟩) := rfl
example : stored Nat.succ even digit 0 [1,3,1] = (242, ⟨6,4,10,9⟩) := rfl
example : fused Nat.succ even digit 0 [1,3,1] = (242, ⟨0,4,4,9⟩) := rfl
example : fused Nat.succ even digit 0 [1,2,3,1] = (242, ⟨0,5,5,11⟩) := rfl
example : stored Nat.succ even (· + ·) 0 [1,2,3,1] = (8, ⟨7,5,12,11⟩) := rfl
example : fused Nat.succ even (· + ·) 0 [1,2,3,1] = (8, ⟨0,5,5,11⟩) := rfl

example : (fused Nat.succ even (fun ys y => ys ++ [y]) [] [1,3,1,2,5]).1 = [2,4,2,6] :=
  ordered Nat.succ even _

/-- Each map increments a shared counter. The test sees its current parity. -/
def write (s : Nat × List Nat) (x : Nat) := (s.1 + 1, s.2 ++ [x+1])

def interleaved (s : Nat × List Nat) (x : Nat) :=
  (s.1 + 1, push (fun _ => even (s.1 + 1)) (fun ys y => ys ++ [y]) s.2 (x+1))

def staged (xs : List Nat) :=
  let (count,ys) := xs.foldl write (0,[])
  ys.filter (fun _ => even count)

example : staged [1,3] = [2,4] ∧ ([1,3].foldl interleaved (0,[])).2 = [4] :=
  ⟨rfl, rfl⟩

open FirstOrderCompiler

inductive Prim : Ty → Ty → Type where
  | zero : Prim .unit .base
  | increment : Prim .base .base
  | acceptDigit : Prim (.prod .base .base) .base

def meaning : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .zero, _ => 0
  | _, _, .increment, x => x+1
  | _, _, .acceptDigit, (s,y) => push even digit s y

def digits : ListFoldCompiler.Program Prim .base .base :=
  .fold (.prim .zero .unit)
    (.prim .acceptDigit (.pair (.var (.there .here)) (.prim .increment (.var .here))))

/-- Only the result crosses a sound interpretation. -/
theorem compiled (K : ListFoldCompiler.Target Prim) (S : ListFoldCompiler.Sound Nat K meaning)
    (xs : List Nat) :
    S.denote (ListFoldCompiler.compile K digits) xs = (stored Nat.succ even digit 0 xs).1 := by
  rw [ListFoldCompiler.compile_sound, stored_exact]
  unfold digits
  rw [ListFoldCompiler.eval, ListFoldCompiler.iterate_eq_foldl]
  exact (fuse Nat.succ even digit 0 xs).symm

example : ListFoldCompiler.compile (ListFoldCompiler.functionTarget meaning) digits
    [1,3,1,2,5] = 2426 := rfl

end Examples.ProducerFusion

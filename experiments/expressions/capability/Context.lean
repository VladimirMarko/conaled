import Client
import Point

namespace Capability
open AuthorText SquareKit SquareKit.Author FirstOrderCompiler

abbrev wider := [Ty.base, Ty.prod .base .base]
abbrev Bin := FirstOrderCompiler.Representation.Code (FiniteTheory.Op binarySig) wider

/-- An extra slot holds the point, leaving both original inputs accessible. -/
def parametric (t : user_Term) : Bin :=
  lower (n := user_zero) user_active
    (fun l r => .prim (.call _ declared) (.pair l r))
    (fun _ _ => .var .here)
    (.fst (.var (.there .here))) (.snd (.var (.there .here))) t

theorem supplied (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    StackMachine.run (binaryMeaning Word appendWord)
      ((compile (StackMachine.target _ (binaryMeaning Word appendWord)) (parametric t)).code s)
        ((((),x,y),emptyWord),z) = (user_direct t x y,z) :=
  executes (Γ := wider) (P := FiniteTheory.Op binarySig) (n := user_zero) user_active constant
    (fun l r => .prim (.call _ declared) (.pair l r))
    (fun _ _ => .var .here)
    (.fst (.var (.there .here))) (.snd (.var (.there .here))) t
    (binaryMeaning Word appendWord) (((),x,y),emptyWord) appendWord user_blankOps
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) s z

def need := user_local Letter user_xref user_t

theorem required (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := user_zero) user_active user_blankOps need x y s z = ([],z) :=
  cleared need x y s z

theorem no_uniform : ¬ ∃ c : BinaryCode, ∀ x y, x = [] ∨ y = [] →
    ∀ s z, binaryRun Word appendWord s c x y z =
      run (n := user_zero) user_active user_blankOps need x y s z := by
  rintro ⟨c,h⟩
  exact MissingPoint.varying ⟨c, fun x y he s z => (h x y he s z).trans (required x y s z)⟩

theorem restricted (t : user_Term) (y : Word) (s : Tail) (z : StackOf s) :
    user_run t s [] y z = run (n := user_zero) user_active user_blankOps t [] y s z :=
  (user_verified t s [] y z rfl).trans (cleared t [] y s z).symm

theorem specialized (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := user_zero) user_active user_blankOps user_sample x y s z =
      binaryRun Word appendWord s (secondArg binarySig) x y z := by
  rw [cleared, SquareKit.Author.executes]
  rfl

/-- Changing the binary interpretation can expose the point at every
two-input assignment. It also changes the meaning of concatenation. -/
def viaDiagonal (t : user_Term) : BinaryCode :=
  lower (n := user_zero) user_active MissingPoint.op
    (fun _ _ => MissingPoint.op user_X user_X) user_X user_Y t

open MissingPoint in
theorem alternative (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    binaryRun Word contrast s (viaDiagonal t) x y z =
      (fold (n := user_zero) user_active contrast user_blankOps x y t,z) := by
  refine executes (Γ := pairCtx) (P := FiniteTheory.Op binarySig)
    (n := user_zero) user_active constant op (fun _ _ => op user_X user_X) user_X user_Y t
    (binaryMeaning Word contrast) ((),x,y) contrast user_blankOps
    (fun _ _ => rfl) ?_ s z
  intro i p q _
  change contrast x x = []
  simp [contrast]

/-- A faithful representation of both inputs and the binary operation
cannot help, even with a different carrier for the stack. -/
theorem encoding {A : Type} (f : A → A → A) (decode : A → Word)
    (hf : ∀ x y, decode (f x y) = appendWord (decode x) (decode y))
    (t : BinaryCode) (x y : A) (hx : decode x ≠ []) (hy : decode y ≠ [])
    (s : Tail) (z : StackMachine.Stack A s) :
    decode (binaryRun A f s t x y z).1 ≠ [] := by
  rw [SquareKit.Author.executes]
  have ok := MissingPoint.binary_rel f f (fun a _ => decode a ≠ [])
    (fun a b _ _ h _ => by rw [hf]; exact fun e => h (List.append_eq_nil_iff.mp e).1)
    t (x := x) (y := y) (u := x) (v := y) hx hy
  exact ok

end Capability

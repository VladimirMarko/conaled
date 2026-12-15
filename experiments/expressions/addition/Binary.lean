import Controls

namespace ScopedSharing.Fast
open FirstOrderCompiler SquareKit.Author

def joinCode (p q : Code n) : Code n := .prim (.call _ declared) (.pair p q)

/-- Emit m+1 copies of the newest variable, in order. -/
def powers : Nat → Code 1
  | 0 => .var .here
  | m+1 =>
    let t := twice (powers (m / 2))
    if m % 2 = 0 then t else joinCode t (.var .here)
termination_by k => k

def body : Nat → Code 1
  | 0 => twice innerSeed
  | m+1 => joinCode (twice innerSeed) (powers m)

def emitFast (n : Nat) := loop outerSeed (body n) n

variable {A : Type} (f : A → A → A)
    (law : ∀ x y z, f (f x y) z = f x (f y z))

theorem squared (t : Code n) (ρ : Val A (context (ctx n))) :
    val f (twice t) ρ = f (val f t ρ) (val f t ρ) := rfl

include law in
theorem copies (x y v : A) (m : Nat) (a : A) :
    f a (val f (powers m) (((),x,y),v)) = (fun z => f z v)^[m+1] a := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    cases m with
    | zero => rw [powers]; rfl
    | succ k =>
      have smaller := ih (k / 2) (by omega)
      have h : f a (val f (twice (powers (k / 2))) (((),x,y),v)) =
          (fun z => f z v)^[k/2+1 + (k/2+1)] a := by
        rw [squared f (powers (k/2)) (((),x,y),v), ← law, smaller, smaller, ← Function.iterate_add_apply]
      rw [powers]
      split
      · rw [h, show k/2+1+(k/2+1) = k+1+1 by omega]
      · change f a (f (val f (twice (powers (k / 2))) (((),x,y),v)) v) = _
        rw [← law,h,show k+1+1 = (k/2+1+(k/2+1))+1 by omega, Function.iterate_succ_apply']

include law in
theorem body_eq (n : Nat) (x y v : A) :
    val f (body n) (((),x,y),v) = val f (loop innerSeed innerBody n) (((),x,y),v) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [loop_value f innerSeed innerBody (n+1) (((),x,y),v)]
    exact copies f law x y v n (f (f v x) (f v x))

include law in
theorem agrees (n : Nat) (x y : A) :
    val f (emitFast n) ((),x,y) = val f (emit false n nested) ((),x,y) := by
  change val f (loop outerSeed (body n) n) ((),x,y) =
    val f (loop outerSeed (loop innerSeed innerBody n) n) ((),x,y)
  rw [loop_value f outerSeed (body n) n ((),x,y),
    loop_value f outerSeed (loop innerSeed innerBody n) n ((),x,y),
    funext (body_eq f law n x y)]

open FirstOrderCompiler SquareKit.Author StackMachine ScopedFamily IterationCost

theorem run {A : Type} (f : A → A → A) (law : ∀ x y z, f (f x y) z = f x (f y z))
    (k : Nat) (s : Tail) (x y : A) (z : Stack A s) :
    binaryRun A f s (emitFast k) x y z = ((Plan.mk nested (repeated k)).value f x y,z) := by
  refine (executes A f s _ x y z).trans ?_
  exact congrArg (fun w => (w,z))
    ((agrees f law k x y).trans (emit_value f false k nested ((),x,y)))

theorem zero : emitFast 0 = emit false 0 nested := rfl

theorem fast_tick (m i v : Nat) :
    val tick (loop outerSeed (body (m+1)) i) ((),v,v) = v+2+i*3 := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ i ih =>
    change val tick (loop outerSeed (body (m+1)) i) ((),v,v) + 3 = _
    rw [ih,Nat.succ_mul,Nat.add_assoc]

theorem separates (m : Nat) :
    binaryValue Nat tick (emitFast (m+2)) 0 0 ≠
      (Plan.mk nested (repeated (m+2))).value tick 0 0 := by
  rw [nested_tick]
  change val tick (loop outerSeed (body (m+1+1)) (m+2)) ((),0,0) ≠ _
  rw [fast_tick]
  have h := Nat.mul_lt_mul_of_pos_left (show 3 < 2+(m+2) by omega) (show 0 < m+2 by omega)
  exact (Nat.add_lt_add_left h 2).ne

end ScopedSharing.Fast

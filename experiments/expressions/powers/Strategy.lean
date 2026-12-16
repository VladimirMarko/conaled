import Examples.PowerActions
import Binary

/-! Exact uniform admission criteria for the two schedules. The installed loop
uses a slot as the repeated argument and preserves arbitrary saved tails. -/

namespace ScopedSharing.Fast
open FirstOrderCompiler SquareKit.Author
variable {A : Type} (f : A → A → A)

def Works : Prop := ∀ x y v : A, ∀ n : Nat, ∀ a : A,
  f a (val f (powers n) (((), x, y), v)) = RightPowers.run f v (n+1) a

theorem identifies (x y v : A) (n : Nat)
    (h : ∀ i, i < n → ∀ a, f a (val f (powers i) (((), x, y), v)) =
      RightPowers.run f v (i+1) a) :
    val f (powers n) (((), x, y), v) = RightPowers.run f v n v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [powers]; rfl
    | succ m =>
      have earlier := ih (m/2) (by omega) (fun j hj => h j (by omega))
      have t : val f (twice (powers (m/2))) (((), x, y), v) =
          RightPowers.run f v (m/2+1+m/2) v := by
        rw [squared f (powers (m/2)) (((), x, y), v), h (m/2) (by omega), earlier]
        exact (Function.iterate_add_apply _ _ _ _).symm
      rw [powers]
      split
      · rw [t, show m/2+1+m/2 = m+1 by omega]
      · change f (val f (twice (powers (m/2))) (((), x, y), v)) v = _
        rw [t, ← RightPowers.next f v v, show m/2+1+m/2+1 = m+1 by omega]

theorem exact_law : Works f ↔ RightPowers.Prefix f := by
  constructor
  · intro h a v n
    rw [← identifies f v v v n (fun i _ => h v v v i)]
    exact h v v v n a
  · intro h x y v n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a
      rw [identifies f x y v n ih]
      exact h a v n


def Isolated : Prop := ∀ x y v : A, ∀ n : Nat,
  val f (powers n) (((), x, y), v) = RightPowers.run f v n v

theorem isolated_iff : Isolated f ↔ RightPowers.Squares f := by
  constructor
  · intro h v i
    have e := h v v v (i+i+1)
    rw [powers, ite_eq_left (by omega), show (i+i)/2 = i by omega, squared f (powers i) (((), v, v), v), h] at e
    rwa [show i+1+i = i+i+1 by omega]
  · intro h x y v n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [powers]; rfl
      | succ k =>
        have sq := squared f (powers (k/2)) (((), x, y), v)
        rw [ih (k/2) (by omega), h] at sq
        rw [powers]
        split
        · rw [sq, show k/2+1+k/2 = k+1 by omega]
        · change f (val f (twice (powers (k/2))) (((), x, y), v)) v = _
          rw [sq, ← RightPowers.next f v v, show k/2+1+k/2+1 = k+1 by omega]

def shift (x : Code n) : Code (n+1) := Term.rename (fun v => .there v) x

def act : Nat → {n : Nat} → Code n → Code n → Code n
  | 0, _, p, _ => p
  | 1, _, p, v => joinCode p v
  | k+2, _, p, v =>
    .letE (joinCode v v) (act (k/2+1) (shift (if k % 2 = 0 then p else joinCode p v)) (.var .here))
termination_by k => k

theorem doubles (h : RightPowers.Alternative f) (v a : A) (k : Nat) :
    RightPowers.run f (f v v) k a = RightPowers.run f v (2*k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, RightPowers.next, ih, ← h]
    rw [RightPowers.next f v a (2*k+1), RightPowers.next f v a (2*k)]

theorem lifted (p : Code n) (ρ : Val A (context (ctx n))) (z : A) :
    val f (shift p) (ρ, z) = val f p ρ :=
  Term.eval_rename (Δ := .base :: ctx n) (binaryMeaning A f) p (fun v => .there v) ρ (ρ, z) (fun _ => rfl)

theorem works (h : RightPowers.Alternative f) (k : Nat) (p v : Code n)
    (ρ : Val A (context (ctx n))) :
    val f (act k p v) ρ = RightPowers.run f (val f v ρ) k (val f p ρ) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    match k with
    | 0 => rw [act]; rfl
    | 1 => rw [act]; rfl
    | j+2 =>
      rw [act]
      let w := val f v ρ
      let z := if j % 2 = 0 then p else joinCode p v
      change val f (act (j/2+1) (shift z) (.var .here)) (ρ, f w w) = _
      rw [ih (j/2+1) (by omega) (shift z) (.var .here) (ρ, f w w), lifted f z ρ]
      change RightPowers.run f (f w w) (j/2+1) (val f z ρ) = _
      rw [doubles f h]
      unfold z
      split
      · rw [show 2*(j/2+1) = j+2 by omega]
      · rw [show j+2 = 2*(j/2+1)+1 by omega]
        exact (Function.iterate_succ_apply _ _ _).symm

def Applies : Prop := ∀ (a v : A) k,
  val f (act k (n := 0) (firstArg binarySig) (secondArg binarySig)) ((), a, v) =
    RightPowers.run f v k a

theorem applies_iff : Applies f ↔ RightPowers.Alternative f := by
  constructor
  · intro h a v
    have w := h a v 2
    have two (p q : Code 0) : act 2 p q = .letE (joinCode q q) (joinCode (shift p) (.var .here)) := by
      rw [act]; exact congrArg (Term.letE (joinCode q q)) (show act 1 (shift p) (.var .here) = _ by rw [act])
    exact w.symm.trans (congrArg (fun p : Code 0 => val f p ((), a, v))
      (two (firstArg binarySig) (secondArg binarySig)))
  · intro h a v k
    exact works f h k (n := 0) (firstArg binarySig) (secondArg binarySig) ((), a, v)

def byBits (k : Nat) : Code 1 := act k (twice innerSeed) (.var .here)

theorem bits_eq (h : RightPowers.Alternative f) (k : Nat) (x y v : A) :
    val f (byBits k) (((), x, y), v) = val f (loop innerSeed innerBody k) (((), x, y), v) := by
  rw [loop_value f innerSeed innerBody k (((), x, y), v)]
  exact works f h k (twice innerSeed) (.var .here) (((), x, y), v)

open StackMachine ScopedFamily IterationCost

theorem install (k : Nat) (b : Code 1)
    (e : ∀ x y v : A, val f b (((), x, y), v) =
      val f (loop innerSeed innerBody k) (((), x, y), v))
    (s : Tail) (x y : A) (z : Stack A s) :
    binaryRun A f s (loop outerSeed b k) x y z =
      ((Plan.mk nested (repeated k)).value f x y, z) := by
  refine (executes A f s _ x y z).trans ?_
  apply congrArg (fun w => (w, z))
  refine Eq.trans ?_ (emit_value f false k nested ((), x, y))
  change val f (loop outerSeed b k) ((), x, y) =
    val f (loop outerSeed (loop innerSeed innerBody k) k) ((), x, y)
  rw [loop_value f outerSeed b k ((), x, y),
    loop_value f outerSeed (loop innerSeed innerBody k) k ((), x, y),
    funext (e x y)]

theorem install_bits (h : RightPowers.Alternative f) (k : Nat)
    (s : Tail) (x y : A) (z : Stack A s) :
    binaryRun A f s (loop outerSeed (byBits k) k) x y z =
      ((Plan.mk nested (repeated k)).value f x y, z) :=
  install f k _ (bits_eq f h k) s x y z

theorem install_fast (h : RightPowers.Prefix f) (k : Nat)
    (s : Tail) (x y : A) (z : Stack A s) :
    binaryRun A f s (emitFast k) x y z =
      ((Plan.mk nested (repeated k)).value f x y, z) := by
  refine install f k (body k) ?_ s x y z
  intro a b v
  cases k with
  | zero => rfl
  | succ n =>
    rw [loop_value f innerSeed innerBody (n+1) (((), a, b), v)]
    exact (exact_law f).mpr h a b v n (f (f v a) (f v a))

open RightPowers.Trial

private theorem cycle_bits (k : Nat) (x y : Fin 4) (s : Tail) (z : Stack (Fin 4) s) :
    binaryRun _ cycle s (loop outerSeed (byBits k) k) x y z =
      ((Plan.mk nested (repeated k)).value cycle x y, z) :=
  install_bits cycle cycle_alt k s x y z

private theorem loose_fast (k : Nat) (x y : Fin 3) (s : Tail) (z : Stack (Fin 3) s) :
    binaryRun _ loose s (emitFast k) x y z =
      ((Plan.mk nested (repeated k)).value loose x y, z) :=
  install_fast loose loose_prefix k s x y z

private theorem bad_three : ¬ Works cycle :=
  fun h => cycle_failure ((exact_law _).mp h)

private theorem bad_tick : ¬ Applies tick := by
  intro h
  have := (applies_iff _).mp h 0 0
  contradiction

def fastPair (k : Nat) : Code 0 :=
  .letE (secondArg binarySig) (joinCode (shift (n := 0) (firstArg binarySig)) (powers k))


private theorem split_isolated : Isolated splitPower :=
  (isolated_iff _).mpr split_squares

private theorem cycle_isolated : Isolated cycle :=
  (isolated_iff _).mpr fun v i => cycle_powers v i i

theorem fast_pair_value (h : Isolated f) (i : Nat) (a v : A)
    (s : Tail) (z : Stack A s) :
    binaryRun _ f s (fastPair i) a v z = (f a (RightPowers.run f v i v), z) := by
  refine (executes A f s _ a v z).trans ?_
  change (f a (val f (powers i) (((), a, v), v)), z) = _
  rw [h]

private theorem cycle_two (a v : Fin 4) (s : Tail) (z : Stack (Fin 4) s) :
    binaryRun _ cycle s (fastPair 1) a v z = (RightPowers.run cycle v 2 a, z) := by
  rw [fast_pair_value _ cycle_isolated]
  exact congrArg (fun x => (x, z)) (cycle_alt a v).symm

private theorem cycle_three (s : Tail) (z : Stack (Fin 4) s) :
    binaryRun _ cycle s (fastPair 2) 3 1 z = (0, z) ∧
    RightPowers.run cycle 1 3 3 = 3 := by
  rw [fast_pair_value _ cycle_isolated]
  exact ⟨rfl, rfl⟩

def compare (n : Nat) (a v : Fin 4) :=
  let p := (firstArg binarySig : Code 0)
  let q := (secondArg binarySig : Code 0)
  let test := fun t => binaryRun _ cycle [.base] t a v (2, ())
  (test (fastPair n), test (act (n+1) (n := 0) p q), RightPowers.run cycle v (n+1) a)

#eval compare 1 3 1
#eval compare 2 3 1

end ScopedSharing.Fast

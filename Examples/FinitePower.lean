import SquareKit.FiniteMonoidPower
import SquareKit.FirstOrderRepresentation

/-! A natural operation on finite monoids, separated from every first-order term
by a finite capped addition model tailored to the candidate. -/
namespace FinitePower
variable {A B : Type} [Monoid A] [Monoid B]

def Cap (k : Nat) := Fin (k+1)

variable {k : Nat}

instance : Fintype (Cap k) := inferInstanceAs (Fintype (Fin (k+1)))

def size (x : Cap k) := (x : Fin (k+1)).val

def clip (k n : Nat) : Cap k := (⟨min k n, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (k+1))

theorem eq {x y : Cap k} (h : size x = size y) : x = y := Fin.ext h

instance : Monoid (Cap k) where
  one := clip k 0
  mul a b := clip k (size a + size b)
  one_mul a := by
    apply eq
    change min k (min k 0 + size a) = size a
    have : size a < k+1 := (a : Fin (k+1)).isLt
    omega
  mul_one a := by
    apply eq
    change min k (size a + min k 0) = size a
    have : size a < k+1 := (a : Fin (k+1)).isLt
    omega
  mul_assoc a b c := by
    apply eq
    change min k (min k (size a + size b) + size c) =
      min k (size a + min k (size b + size c))
    omega

theorem clip_add (k x y : Nat) : clip k (x+y) = clip k x * clip k y := by
  apply eq
  change min k (x+y) = min k (min k x + min k y)
  omega

theorem count (k n : Nat) : clip k 1 ^ n = clip k n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, ← clip_add]

theorem saturated (k : Nat) : size (power (clip k 1)) = k := by
  have h := idem (clip k 1)
  unfold IsIdempotentElem power at h
  unfold power
  rw [count] at h ⊢
  rw [← clip_add] at h
  have he := congrArg size h
  let n := (Fintype.card (Cap k)).factorial
  have pos : 0 < n := Nat.factorial_pos _
  change min k (n+n) = min k n at he
  change min k n = k
  omega

open FirstOrderCompiler FirstOrderCompiler.Representation

inductive Symbol : Ty → Ty → Type where
  | point : Symbol .unit .base
  | join : Symbol (.prod .base .base) .base

def ops {A : Type} [Monoid A] : Algebra Symbol A
  | _, _, .point, _ => 1
  | _, _, .join, p => p.1 * p.2

def countOps : Algebra Symbol Nat
  | _, _, .point, _ => 0
  | _, _, .join, p => p.1 + p.2

theorem preserves_clip (k : Nat) : Preserves countOps ops (clip k) := by
  intro _ _ s x
  cases s
  · rfl
  · exact clip_add k x.1 x.2

/-- Count variable occurrences semantically, even through sharing and products. -/
theorem fails (t : Term Symbol [.base] .base) :
    ∃ k : Nat, eval ops t ((), clip k 1) ≠ power (clip k 1) := by
  let n : Nat := eval countOps t ((), 1)
  refine ⟨n+1, ?_⟩
  intro h
  have small : clip (n+1) n = eval ops t ((), clip (n+1) 1) :=
    natural_realize t _ _ _ _ _ (preserves_clip (n+1)) 1
  have e := (congrArg size (small.trans h)).trans (saturated _)
  change min (n+1) n = n+1 at e
  exact Nat.succ_ne_self n (e.symm.trans (min_eq_right (Nat.le_succ n)))

theorem preserves_power [Fintype A] [Fintype B] (f : A → B)
    (h : Preserves ops ops f) (x : A) : f (power x) = power (f x) :=
  natural (A := A) (B := B) {
    toFun := f
    map_one' := h .point ()
    map_mul' := fun a b => h .join (a, b) } x

theorem no_term :
    ¬ ∃ t : Term Symbol [.base] .base,
      ∀ (X : Type) [Monoid X] [Fintype X] (x : X), eval ops t ((), x) = power x := by
  rintro ⟨t, h⟩
  obtain ⟨k, bad⟩ := fails t
  exact bad (h (Cap k) (clip k 1))

end FinitePower

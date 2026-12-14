import Mathlib.Algebra.Free

/-! Explicit operations and elimination rules for the author experiment.
The trees carry a binary operation with no laws. Nonempty words carry
its associative counterpart. Both folds use mathlib universal properties. -/

namespace SquareKit.Author

abbrev Trees (X : Type) := FreeMagma X
def leafOf (X : Type) (x : X) : Trees X := FreeMagma.of x
def forkOf (X : Type) (p q : Trees X) : Trees X := p * q

def foldTree (X A : Type) (f : A → A → A) (r : X → A) (p : Trees X) : A :=
  letI : Mul A := ⟨f⟩
  FreeMagma.lift r p

theorem branching (X : Type) (P : Trees X → Prop) (start : ∀ x, P (leafOf X x))
    (step : ∀ p q, P p → P q → P (forkOf X p q)) (p : Trees X) : P p :=
  FreeMagma.recOnMul p start step

abbrev NonemptyWord (X : Type) := FreeSemigroup X
def singletonOf (X : Type) (x : X) : NonemptyWord X := FreeSemigroup.of x
def glue (X : Type) (p q : NonemptyWord X) : NonemptyWord X := p * q

theorem associativity (X : Type) (p q r : NonemptyWord X) :
    glue X (glue X p q) r = glue X p (glue X q r) :=
  mul_assoc p q r

def foldNonempty (X A : Type) (f : A → A → A) (law : ∀ a b c, f (f a b) c = f a (f b c))
    (r : X → A) (w : NonemptyWord X) : A :=
  letI : Semigroup A := { mul := f, mul_assoc := law }
  FreeSemigroup.lift r w

theorem multiplicative (X A : Type) (f : A → A → A) (law : ∀ a b c, f (f a b) c = f a (f b c))
    (r : X → A) (p q : NonemptyWord X) :
    foldNonempty X A f law r (glue X p q) = f (foldNonempty X A f law r p) (foldNonempty X A f law r q) := by
  let _ : Semigroup A := { mul := f, mul_assoc := law }
  exact map_mul (FreeSemigroup.lift r) p q

theorem symmetry (A : Type) (x y : A) (h : x = y) : y = x := h.symm
theorem congruence2 (A : Type) (f : A → A → A) (p q a b : A) (h : p = a) (k : q = b) :
    f p q = f a b := congrArg₂ f h k

abbrev Impossible := False
abbrev Test (p : Prop) := Decidable p
abbrev EqualityTest (X : Type) := DecidableEq X
abbrev bitTest : EqualityTest Bool := inferInstance
abbrev nonemptyTest (X : Type) (check : EqualityTest X) : EqualityTest (NonemptyWord X) :=
  letI := check
  inferInstance
abbrev transportTest (p q : Prop) (check : Test p) (f : p → q) (g : q → p) : Test q :=
  @decidable_of_iff q p ⟨f,g⟩ check
def resultOf (p : Prop) (check : Test p) : Bool := @decide p check

abbrev PlusOne (X : Type) := Option X
def latest (X : Type) : PlusOne X := none
def older (X : Type) (x : X) : PlusOne X := some x
def extendBy (X A : Type) (v : A) (r : X → A) : PlusOne X → A
  | none => v
  | some i => r i

end SquareKit.Author

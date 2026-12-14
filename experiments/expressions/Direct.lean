import Examples.ExpressionLibrary

/-! Direct application of the same ordinary Lean exports used in the
expression files. No extra tactics for the quantified comparison. -/

namespace DirectComparison
open SquareKit.Author

def follow (f : Arrow) : Arrow := after f shift
def left : Arrow := follow identity
def right : Arrow := follow shift

def result (m : Table) (f : Arrow) (p : Code) : Point :=
  observe m (interpret f p) low low

def Agree (m : Table) (p : Code) : Prop :=
  evenOdd (result m left p) = evenOdd (result m right p)

theorem staged (f : Arrow) (p : Code) :
    interpret (follow f) p = interpret shift (interpret f p) :=
  stages f shift p

theorem first : result swap left initial = high := rfl
theorem second : result swap right initial = low := rfl
theorem separated : result swap left initial ≠ result swap right initial := by decide +kernel
theorem accepts : Agree swap initial ∧ Agree fixed initial := ⟨rfl,rfl⟩

def expr := plus input (opposite input)
def Share (a b : Expr) : Prop := ∀ x : Rational, point a x = point b x

theorem agrees : Share expr zero := fun x => cancel x

def Common (f g : Expr) (b : Box) (x : Rational) :=
  Inside (image f b) (point g x) ∧ Inside (image g b) (point g x)

theorem together (f g : Expr) (e : Share f g) (b : Box) (x : Rational) (h : Inside b x) :
    Common f g b x :=
  ⟨along Rational (Inside (image f b)) (point f x) (point g x) (e x) (enclose f b x h),
    enclose g b x h⟩

theorem instance_applied (b : Box) (x : Rational) (h : Inside b x) :
    Common expr zero b x :=
  together expr zero agrees b x h

theorem output : image expr unit = wide := by decide +kernel
theorem output_zero : image zero unit = origin := rfl
theorem distinct : image expr unit ≠ image zero unit := by decide +kernel

end DirectComparison

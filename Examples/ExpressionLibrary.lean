import Examples.QueueLibrary
import Examples.PathControls
import Applications.Intervals.Arithmetic

/-! Library exports for the expression experiment. Explicit arguments let
the author inspect every intermediate value, proposition and proof. -/
namespace SquareKit.Author
open FirstOrderCompiler

/-- Small carrier types. The universe of these types itself lives one level higher. -/
abbrev Small := Type

abbrev Truth := Prop
abbrev Equal (A : Type) (x y : A) := x = y
abbrev Different (A : Type) (x y : A) := x ≠ y
theorem same (A : Type) (x : A) : Equal A x x := rfl
def Both (p q : Prop) := p ∧ q
theorem pair (p q : Prop) (a : p) (b : q) : Both p q := ⟨a,b⟩
theorem along (A : Type) (P : A → Prop) (x y : A) (e : Equal A x y)
    (h : P x) : P y := e ▸ h

section Finite
open FiniteTheory FiniteTheory.Translation FiniteTheory.Translation.Paths

abbrev Arrow := MapOf language language
abbrev Table := Model 3
abbrev Point := Value 3
abbrev Code := Program language

def identity : Arrow := Interpretation.ident
def shift : Arrow := addTwo
def after (f g : Arrow) : Arrow := Interpretation.compose f g
def initial : Code := .prim (.call start (by decide)) .unit
def advance (p : Code) : Code := .prim (.call step (by decide)) p
def interpret (f : Arrow) (p : Code) : Code := Interpretation.translate f p
def swap : Table := four
def fixed : Table := [("start",[0]),("step",[0,1,2,3])]
def observe (m : Table) (p : Code) (x v : Point) : Point := run m p x v
def low : Point := 0
def high : Point := 2
def evenOdd (x : Point) : Nat := x.val % 2
abbrev Number := Nat

theorem stages (f g : Arrow) (p : Code) :
    Equal Code (interpret (after f g) p) (interpret g (interpret f p)) :=
  Interpretation.translate_compose f g p

end Finite

section Arithmetic
open IntervalAnalysis

abbrev Box := Interval
abbrev Rational := ℚ
abbrev Expr := Term Arithmetic.Prim [.base] .base
def input : Expr := .var .here
def zero : Expr := .prim (.literal 0) .unit
def plus (a b : Expr) : Expr := .prim .add (.pair a b)
def opposite (a : Expr) : Expr := .prim .neg a
def Inside (b : Box) (x : Rational) := Contains b x
def image (a : Expr) (b : Box) : Box := (compile a).impl ((),b)
def point (a : Expr) (x : Rational) : Rational := eval Arithmetic.meaning a ((),x)

theorem enclose (a : Expr) (b : Box) (x : Rational) (h : Inside b x) :
    Inside (image a b) (point a x) :=
  compile_contains a (box := ((),b)) (ρ := ((),x)) ⟨True.intro,h⟩

theorem cancel (x : Rational) : Equal Rational (x + -x) 0 := point_cancellation x

def unit : Box := unitBox
def wide : Box := ⟨-2,2⟩
def origin : Box := singleton 0

end Arithmetic
end SquareKit.Author

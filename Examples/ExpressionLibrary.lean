import Examples.AssignmentLibrary
import Examples.BindingLibrary
import Examples.SlotLibrary
import Examples.ScopeLibrary
import Examples.EvidenceLibrary
import Examples.FrontLibrary
import Examples.FreeAlgebraLibrary
import Examples.FactorLibrary
import Examples.QueueLibrary
import Examples.WordLibrary
import Examples.PathControls
import Applications.Intervals.Arithmetic

/-! Library exports for the expression experiment. Explicit arguments let
the author inspect every intermediate value, proposition and proof. -/
namespace SquareKit.Author
open FirstOrderCompiler

/-- Small carrier types. The universe of these types itself lives one level higher. -/
abbrev Small := Type

/-- Eliminate an empty family at the result level inferred by Lean. -/
def eliminateNone.{u} (P : Fin 0 → Type u) : ∀ i, P i := fun i => Fin.elim0 i

/-- Monomorphic interface for small result families in explicit source checks. -/
def noneSmall (P : Fin 0 → Type) : ∀ i, P i := eliminateNone P

theorem branches (A : Type) (P : Option A → Prop) (v : P none)
    (r : ∀ i, P (some i)) : ∀ x, P x := fun x => Option.rec v r x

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
def pointOne : Point := 1
def pointThree : Point := 3
def evenOdd (x : Point) : Nat := x.val % 2
abbrev Number := Nat

theorem stages (f g : Arrow) (p : Code) :
    Equal Code (interpret (after f g) p) (interpret g (interpret f p)) :=
  Interpretation.translate_compose f g p

def nilIndex : Number := 0
def nextIndex (x : Number) : Number := x+1
abbrev Valid (x : Number) := x < 4
def checked (x : Number) (h : Valid x) : Point := ⟨x,h⟩

def choose (a b c d : Point) (i : Point) : Point :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))) i

def table (seed : Point) (f : Point → Point) : Table :=
  [("start",[seed]),("step",List.ofFn f)]

theorem entry (seed : Point) (f : Point → Point) (i : Point) :
    applyTable (table seed f) start () = seed ∧
      applyTable (table seed f) step i = f i := by
  refine ⟨rfl,?_⟩
  change (List.ofFn f)[i.val]?.getD 0 = _
  rw [List.getElem?_ofFn,dite_eq_left i.isLt]
  rfl

abbrev Input := Ty
def constant : Input := .unit
def unary : Input := .base
abbrev Image (a : Input) := FiniteTheory.Expr language [a]
def arg : Image unary := .var .here
def root (a : Input) : Image a := .prim (.call start (by decide)) .unit
def up (a : Input) (t : Image a) : Image a :=
  .prim (.call step (by decide)) t

def mapping (s : Image constant) (f : Image unary) : Arrow :=
  extend start s (extend step f empty)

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

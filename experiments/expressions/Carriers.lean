import Examples.ExpressionLibrary

/-! Direct comparison and concrete witnesses for the abstract expression trial. -/
namespace CarrierTrial
open SquareKit.Author

theorem common (T B X : Type) (denote : T → X → X) (run : T → B → B)
    (rel : B → X → Prop)
    (sound : ∀ a b x, rel b x → rel (run a b) (denote a x))
    (p q : T) (agree : ∀ x, denote p x = denote q x) (b : B) (x : X) (h : rel b x) :
    rel (run p b) (denote q x) ∧ rel (run q b) (denote q x) :=
  ⟨(agree x) ▸ sound p b x h,sound q b x h⟩

theorem interval (b : Box) (x : Rational) (h : Inside b x) :
    Inside (image (plus input (opposite input)) b) (point zero x) ∧
    Inside (image zero b) (point zero x) :=
  common Expr Box Rational point image Inside enclose
    (plus input (opposite input)) zero cancel b x h

theorem nonfunctional : Inside unit 0 ∧ Inside unit 1 ∧ (0 : Rational) ≠ 1 := by
  norm_num [Inside,IntervalAnalysis.Contains,unit,IntervalAnalysis.unitBox]

def early := put red (put blue (pop done))
def late := put red (pop (put blue done))

theorem layouts (b : Layout) (x : Word) (h : Represents b x) :
    Represents (layoutRun early b) (reference late x) ∧
    Represents (layoutRun late b) (reference late x) :=
  common Edits Layout Word reference layoutRun Represents represented
    early late (slide red blue done) b x h

theorem lists (b x : Word) (h : Identical b x) :
    Identical (listRun early b) (reference late x) ∧
    Identical (listRun late b) (reference late x) :=
  common Edits Word Word reference listRun Identical identical
    early late (slide red blue done) b x h

theorem empty_states :
    layoutRun early emptyLayout = ([blue],[]) ∧ layoutRun late emptyLayout = ([],[blue]) ∧
    listRun early emptyWord = [blue] ∧ listRun late emptyWord = [blue] := by
  decide +kernel

end CarrierTrial

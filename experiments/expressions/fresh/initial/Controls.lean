import Alternative
open Starter Alternative

namespace Controls

def forget : Input → Prefixer
  | .x => fun _ => []
  | .y => push [true]

theorem empty_check :
    ∀ i, forget i [] = valuation ([],[true]) i := by
  intro i
  cases i <;> rfl

theorem lost_suffix :
    emit (.cat (.var .x) (.var .y)) forget [] ≠
      meaning (.cat (.var .x) (.var .y)) (valuation ([],[true])) := by
  decide

def dropped : Term Input :=
  .peel (.var .x) (.cat (.var .y) (.var .y))
    (.peel (.var (.inl .tail)) (.cat (.var (.inr .y)) (.var (.inl .head)))
      (.cat (.var (.inr (.inl .head)))
        (.cat (.var (.inl .head))
          (.cat (.var (.inr (.inr .y))) (.var (.inr (.inl .tail)))))))

def runDropped (p : Word × Word) := emit dropped (push ∘ valuation p) []
def wrongTarget (p : Word × Word) (w : Word) := w = meaning dropped (valuation p)
theorem passes (p : Word × Word) : wrongTarget p (runDropped p) :=
  agreement dropped (valuation p)
def wrong : AuthorProject.Entry (Word × Word) Word :=
  ⟨runDropped, wrongTarget, passes, parsePair, display⟩

theorem fits_examples :
    wrong.execute ([false,true],[true]) = [false,true,true,true] ∧
    wrong.execute ([true,false],[true]) = [true,false,true,false] ∧
    wrong.execute ([],[false,true]) = [false,true,false,true] :=
  ⟨rfl,rfl,rfl⟩

theorem longer :
    entry.execute ([false,true,true],[false]) = [true,false,true,false,true,true] :=
  installed _

theorem separates :
    wrong.execute ([false,true,true],[false]) ≠ entry.execute ([false,true,true],[false]) := by
  rw [longer]
  decide

#print axioms Alternative.emit_eq
#print axioms Alternative.agreement
#print axioms Alternative.selected
#print axioms Alternative.entry
#print axioms Alternative.installed
#print axioms fits_examples
#print axioms separates
#print axioms lost_suffix
#check @emit_eq
#check @agreement
#check @installed

end Controls

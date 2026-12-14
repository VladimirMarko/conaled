import Equivalent

/-! A lowering error shared by two runs. -/
namespace EditComparison
open AuthorText DocumentEdit
open SquareKit.Author (assemble unary stack singleTail pushTail)

def wrong (p : user_Plan) : user_Code :=
  assemble user_ctx unary unary (user_project p.1) (user_project p.1)

def faulty (p : user_Edit) (d : Document) (w : Word) : Document × Word × Unit :=
  stack user_ctx user_ctx singleTail (wrong (user_plan p)) d (pushTail w)

theorem repeats (d : Document) (w : Word) :
    faulty user_trial d w = ((d.1,d.1),w,()) := by
  exact SquareKit.Author.execution user_ctx user_ctx singleTail (wrong (user_plan user_trial)) d (pushTail w)

/-- Even with two different tails, equality of the returned documents is useless here. -/
example (d : Document) (w v : Word) :
    (faulty user_trial d w).1 = (faulty user_trial d v).1 := by
  rw [repeats,repeats]

example : (faulty user_trial marker [true]).1 ≠ run trial marker := by
  rw [repeats]
  decide

end EditComparison

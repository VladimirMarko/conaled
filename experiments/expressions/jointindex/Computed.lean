import Start
namespace SquareKit.PendingIndex

#eval describe task.report

theorem answer : ∀ u, task.Solves u ↔ u = solution :=
  task.answer solution rfl

end SquareKit.PendingIndex

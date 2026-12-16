import Challenge
namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm Collision

def solution : IndexTerm Bool :=
  .successor (.double (.double (.successor (.successor
    (.double (.successor (.double (.successor (.var true)))))))))

theorem answer : ∀ u, task.Solves u ↔ u = solution :=
  task.answer solution rfl

end SquareKit.PendingIndex

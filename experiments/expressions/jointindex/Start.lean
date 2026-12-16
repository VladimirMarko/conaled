import Question

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport IndexTerm Collision

def task : Question := ⟨sound, changed⟩

def solution : IndexTerm Bool := .successor (.var true)

end SquareKit.PendingIndex

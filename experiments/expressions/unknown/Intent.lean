import Trial
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket

private theorem intended :
    offer.answer.plan = ⟨"field", .successor (.double (.successor (.var m))),
      ⟨"oak", .successor (.double (.var m))⟩, ⟨"ash", .double (.successor (.successor (.var m)))⟩⟩ ∧
    offer.answer.selected = .first ∧
    offer.argument = .double (.successor (.var m)) ∧
    offer.answer.output .first = .successor (.double (.successor (.successor (.double (.var m))))) ∧
    offer.answer.output .second = .successor (.double (.successor (.double (.successor (.successor (.var m)))))) ∧
    key (offer.answer.output .first) 2 = 13 ∧ key (offer.answer.output .second) 2 = 19 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

import Trial
open SquareKit SquareKit.ContextualPacket SquareKit.IndependentPacket
open SquareKit.DependentPairTypedClient SquareKit.DependentPairTheoryTransport

private theorem intended :
    answer.plan = ⟨"field", .double (.successor (.successor (.double (.var m)))),
      ⟨"pine", .successor (.successor (.double (.double (.var m))))⟩,
      ⟨"slate", .double (.double (.double (.successor (.var m))))⟩⟩ ∧
    answer.selected = .second ∧
    answer.output .first = .double (.successor (.successor (.double (.successor (.successor (.double (.double (.var m)))))))) ∧
    answer.output .second = .double (.successor (.successor (.double (.double (.double (.double (.successor (.var m)))))))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def translateBoth (s : Side) := answer.translated s

private theorem values :
    key (answer.output .first) 2 = 44 ∧ key (answer.output .second) 2 = 100 :=
  ⟨rfl, rfl⟩

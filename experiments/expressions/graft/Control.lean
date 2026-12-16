import Named

open SquareKit SquareKit.ContextualPacket SquareKit.IndependentPacket
open SquareKit.DependentPairTypedClient SquareKit.DependentPairTheoryTransport

private theorem intent :
    answer.plan = ⟨"field", .successor (.var m), ⟨"red", .double (.var m)⟩, ⟨"blue", .var m⟩⟩ ∧
    answer.selected = .second ∧
    answer.output .first = .successor (.double (.var m)) ∧
    answer.output .second = .successor (.var m) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def transfer (s : Side) := answer.translated s
def shift (s : Side) := payloadSite (answer.output s)
#eval [Side.first, Side.second].map fun i =>
  (answer.plan.atSide i |>.label,
    (readBack (answer.output i) 2 1).map LanguagePacket.fields)

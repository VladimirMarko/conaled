import Deploy

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport ContextualPacket IndependentPacket LanguagePacket

/-- A typed projection comes with a choice in the smaller scope, before both calls. -/
structure Offer where
  answer : Answer
  argument : Input
  supply : Payload answer.plan.base (t argument.expression)

def install (name : String) (r : Input) (left right : Use) (side : Side) : Offer :=
  ⟨share ⟨name, .successor r, left, right⟩ side (native _), r, designated r⟩

theorem supplied (o : Offer) (i : Side) :
    o.answer.output i = .successor (plug o.argument (o.answer.plan.atSide i).argument) := by
  unfold Answer.output Plan.index
  rw [(designated_iff _ _).mp ⟨o.supply⟩]
  rfl

theorem selected_expansion (o : Offer) (i : Side) :
    recover (o.answer.plan.atSide i).argument (o.answer.output i) = some o.answer.plan.base :=
  (recover_iff _ _ _).mpr rfl

end SquareKit.PendingIndex

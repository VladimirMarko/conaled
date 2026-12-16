import Offer

namespace SquareKit.PendingIndex
open DependentPairTheoryTransport ContextualPacket IndependentPacket LanguagePacket
open NativeBit.Reflection

/-- Recovering the same expression from both examples is exactly joint factorization. -/
theorem compatible (a b u v : Word) :
    (∃ k, recover a u = some k ∧ recover b v = some k) ↔
    ∃ k, plug k a = u ∧ plug k b = v := by
  simp only [recover_iff]

/-- The same expanded syntax on two different arguments need not come from
a single choice, even though the two required indices both admit payloads. -/
private theorem clash (a : Word) :
    let b := IndexTerm.double a
    let u := IndexTerm.successor b
    recover a u = some (.successor (.double (.var m))) ∧
    recover b u = some (.successor (.var m)) ∧
    ¬ ∃ k, plug k a = u ∧ plug k b = u := by
  dsimp
  refine ⟨(recover_iff _ _ _).mpr rfl, (recover_iff _ _ _).mpr rfl, ?_⟩
  rintro ⟨k,h,h'⟩
  have ha : k = .successor (.double (.var m)) := unique a h
  have hb : k = .successor (.var m) := unique (.double a) h'
  cases ha.symm.trans hb

private theorem absent (a : Word) : recover (.double a) (.successor a) = none := by
  cases h : recover (.double a) (.successor a) with
  | none => rfl
  | some k =>
    have e := (recover_iff _ _ _).mp h
    rw [via_act] at e
    have d := IndexTerm.act_depth (V := SingleV) (fun _ => IndexTerm.double a) k
    rw [e] at d
    simp only [IndexTerm.depth] at d
    have z : k.depth = 0 := by omega
    cases k <;> simp [IndexTerm.depth, IndexTerm.act] at *

end SquareKit.PendingIndex

namespace SquareKit.PendingIndex
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient IndependentPacket
open ContextualPacket LanguagePacket FirstOrderCompiler

private theorem doubled (a : Input) :
    ¬ ∃ v, Nonempty (Payload (.double a) v) := by
  rw [possible]
  rintro ⟨_,h⟩
  cases h

/-- Inspect both forms of the selected expression and link the two
machines to obtain the original observation. -/
private theorem selected (o : Offer) {D : Type}
    (model : Contextual.Algebra projectionSignature D) (ρ : Slots → D)
    (n v : Nat) {tail} (z : StackMachine.Stack Nat tail) :
    let k := o.answer.plan.base
    let a := (o.answer.plan.atSide o.answer.selected).argument
    let out := o.answer.output o.answer.selected
    instantiate (fun x => projectionToElimination.act (under a x))
      (fun j => projectionToElimination.act (solve k j)) translated =
      target (indexCode out) ∧
    (model.augment (model.interpretArgs ρ (solve k))).eval
      (fun x => model.eval ρ (under a x)) schema = model.eval ρ (source out) ∧
    StackMachine.run denote (((prepare a).code tail).append (machine k tail)) ((((), n), v), z) =
      ((key k (key a n), v), z) := by
  let a := (o.answer.plan.atSide o.answer.selected).argument
  exact ⟨translate o.answer.plan.base a, interpret model ρ o.answer.plan.base a,
    (linked o.answer.plan.base a n v z).trans (o.answer.runs o.answer.selected n v z)⟩

end SquareKit.PendingIndex

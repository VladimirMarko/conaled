import Bridge

set_option autoImplicit false
set_option warningAsError true
namespace Surfaces.Compact
open FRPSpec.FiniteSum Progress.Feedback

/-- Keep the captured state outside the sum elimination. -/
def offer (s : Bool) : Source port .bool .bool where
  seed := .constant s
  body := .pair (.var (.there .here)) (.caseE (.var .here)
    (.caseE (.test (.var .here))
      (.var (.there (.there (.there .here))))
      (.not (.var (.there (.there (.there .here))))))
    (.not (.var .here)))

theorem law (s : Bool) : (offer s).meaning.mealy = original := by
  funext b x
  cases x with
  | inl v | inr v => cases b <;> cases v <;> rfl

theorem replay (s : Bool) (xs : List Input) :
    let i := (offer s).program
    let result := run i.machine.mealy i.initial (xs.map (encode (a := port)))
    List.Forall₂ (fun x y => decode .bool y = some x) (run original s xs).1 result.1 ∧
      decode .bool result.2 = some (run original s xs).2 := by
  have h := (offer s).run_correct xs _ (Source.encoded_inputs (a := port) xs)
  rw [law] at h
  exact h

theorem work (s : Bool) : (build original s).tickWork = 913 ∧
    (offer s).tickWork = 211 := by cases s <;> constructor <;> rfl
end Surfaces.Compact

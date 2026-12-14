import Applications.Stack.Interpretation

/-! Distinguish exact syntax, result values and primitive dispatches. -/
namespace Examples.InterpretedOperations
open FirstOrderCompiler FirstOrderCompiler.Interpretation

inductive Source : Ty → Ty → Type where
  | seed : Source .base .base
  | twice : Source .base .base
  | ignore : Source .base .base
  | swap : Source (.prod .base .base) .base

inductive Middle : Ty → Ty → Type where
  | step : Middle .base .base
  | zero : Middle .unit .base
  | mix : Middle (.prod .base .base) .base

inductive Final : Ty → Ty → Type where
  | next : Final .base .base
  | origin : Final .unit .base
  | cut : Final (.prod .base .base) .base

def first : Interpretation Source Middle
  | _, _, .seed => .prim .step (.var .here)
  | _, _, .twice => .prim .mix (.pair (.var .here) (.var .here))
  | _, _, .ignore => .prim .zero .unit
  | _, _, .swap => .prim .mix (.pair (.snd (.var .here)) (.fst (.var .here)))

def second : Interpretation Middle Final
  | _, _, .step => .prim .next (.var .here)
  | _, _, .zero => .prim .origin (.var .here)
  | _, _, .mix => .prim .cut (.var .here)

def both : Interpretation Source Final := compose first second

def meaning : {a b : Ty} → Final a b → Val Nat a → Val Nat b
  | _, _, .next, x => x+1
  | _, _, .origin, _ => 0
  | _, _, .cut, (x,y) => x-y

def raw (p : Source .base .base) : Term Source [.base] .base :=
  .prim p (.prim .seed (.var .here))

open StackMachine StackMachine.Traversal

def inlineCalls (p : Source .base .base) :=
  calls ((compile (StackMachine.target Final meaning) (translate both (raw p))).code [])

def directCalls (p : Source .base .base) :=
  calls ((interpreted both meaning (raw p)).code [])

theorem duplicated : inlineCalls .twice = 3 ∧ directCalls .twice = 2 := by
  unfold inlineCalls
  rw [calls_compile]
  exact ⟨rfl, rfl⟩

theorem discarded : inlineCalls .ignore = 1 ∧ directCalls .ignore = 2 := by
  unfold inlineCalls
  rw [calls_compile]
  exact ⟨rfl, rfl⟩

def arg : Term Final [.prod .base .base] (.prod .base .base) := .var .here

example : Term.pair (.fst arg) (.snd arg) ≠ arg := by
  intro e
  cases e

example (x : Nat × Nat) :
    eval meaning (.pair (.fst arg) (.snd arg)) ((),x) = eval meaning arg ((),x) := rfl

def localTerm : Term Source [.base, .base] .base :=
  .letE (.prim .seed (.var (.there .here)))
    (.prim .swap (.pair (.var .here) (.var (.there .here))))

def exchange : Term.Sub Source [.base, .base] [.base, .base] :=
  Term.Sub.pair (Term.Sub.pair Term.Sub.terminal (.var .here)) (.var (.there .here))

example : Term.subst exchange localTerm =
    .letE (.prim .seed (.var .here))
      (.prim .swap (.pair (.var .here) (.var (.there (.there .here))))) := rfl

example :
    translate both (Term.subst exchange localTerm) =
      Term.subst (onSub both exchange) (translate second (translate first localTerm)) := by
  rw [translate_subst]
  exact congrArg (Term.subst (onSub both exchange)) (translate_compose first second localTerm)

example (x v : Nat) :
    eval meaning (translate both (Term.subst exchange localTerm)) (((),x),v) = x - (v+1) := rfl

example : eval meaning (translate both localTerm) (((),4),1) = 0 ∧
    eval meaning (translate both (Term.subst exchange localTerm)) (((),4),1) = 2 :=
  ⟨rfl,rfl⟩

end Examples.InterpretedOperations

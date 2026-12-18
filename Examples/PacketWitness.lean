import Examples.PacketParser

namespace PacketParser.Witness
open LanguageWitnesses.ParserSession SquareKit.FiniteService CommandChange

def save (t : Bool) (w : Word) := (phase w,t.toNat)

def read (s : Nat × Nat) : Option Mark :=
  if s.1 = 2 then some (false,CommandDriver.test s.2) else none

def service := compiled rich read

theorem correct (t : Bool) :
    Square (oracle (chosen t)) service (Prod.map (save t) id) := by
  apply compile (accepts t)
  intro w
  cases t <;> by_cases h : w = [true,false] <;>
    simp [read,accepted,chosen,successes,h,CommandDriver.test]

theorem histories (t : Bool) (s : Source) (is : List Request) :
    run service (save t s.1,s.2) is =
      Prod.map id (Prod.map (save t) id) (run (oracle (chosen t)) s is) :=
  cuts (correct t) s is

theorem future (t : Bool) :
    unfoldAt service ∘ Prod.map (save t) id = unfoldAt (oracle (chosen t)) :=
  coinduct (correct t)

example : run service ((0,1),false) interruption =
    ([(none,[false],.exhausted),(none,[],.waiting),(none,[false],.exhausted),
      (some (false,true),[],.waiting),(some (false,true),[],.finished),
      (some (false,true),[true],.finished)],(2,1),true) := by
  exact (histories true ([],false) interruption).trans rfl

/-- Loading the opposite policy preserves even the selected production. -/
theorem stale_branch (t : Bool) (w : Word) :
    (read (save (!t) w)).map Prod.fst = (chosen t w).map Prod.fst := by
  by_cases h : w = [true,false] <;> simp [read,save,accepted,chosen,successes,h]

example : (service (save false [true],false) (.feedChunk [false] 1)).1 ≠
    (oracle (chosen true) ([true],false) (.feedChunk [false] 1)).1 := by decide

/-- At a finished empty word, changing the stored policy is detectable
by checkpoint inspection alone, even allowing all future commands. -/
theorem closed_policy :
    (save true [],true) ≠ (save false [],true) ∧
    unfoldAt service (save true [],true) = unfoldAt service (save false [],true) := by
  refine ⟨by decide, ?_⟩
  have fixed (t : Bool) (is : List Request) :
      (run service (save t [],true) is).2 = (save t [],true) := by
    induction is with
    | nil => rfl
    | cons i is ih => cases i <;> exact ih
  funext is i
  unfold unfoldAt
  rw [fixed, fixed]
  cases i <;> rfl

end PacketParser.Witness

import Examples.PacketParser

namespace PacketParser.Recognition
open LanguageWitnesses.ParserSession SquareKit.FiniteService CommandChange

def meaning (w : Word) : Bool := decide (w = [true,false])

def service := compiled small (fun n => decide (n = 2))

theorem letters : Square CommandParser.extend small phase := by
  intro w x
  rw [show phase w = ((phase w,false.toNat) : Nat × Nat).1 from rfl]
  rw [reduced _ x, accepts false w x]
  rfl

theorem correct : Square (oracle meaning) service (Prod.map phase id) := by
  apply compile letters
  intro w
  simp [meaning,accepted]

theorem histories (s : Source) (is : List Request) :
    run service (phase s.1,s.2) is =
      Prod.map id (Prod.map phase id) (run (oracle meaning) s is) :=
  cuts correct s is

theorem forget (t : Bool) (w : Word) : (chosen t w).isSome = meaning w := by
  by_cases h : w = [true,false] <;> simp [chosen,successes,meaning,h]

example : run service (0,false) interruption =
    ([(false,[false],.exhausted),(false,[],.waiting),(false,[false],.exhausted),
      (true,[],.waiting),(true,[],.finished),(true,[true],.finished)],2,true) := by
  exact (histories ([],false) interruption).trans rfl

end PacketParser.Recognition

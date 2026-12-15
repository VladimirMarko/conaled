import Recover

namespace PrefixTrial
open LanguageWitnesses LanguageDerivatives

def silent : U [] := ⟨[], [], rfl, ⟨[⟨[],.inl ⟨rfl⟩⟩], rfl⟩, .inl ⟨rfl⟩⟩

private theorem keeps_empty :
    inspect (w := []) (.yes (.inl silent)) = some ⟨false,[0],0⟩ := rfl

private theorem initial : observeRun 2 [] [] = some (some ⟨false,[],0⟩) := by decide
private theorem first : observeRun 2 [] [false] = some (some ⟨true,[],1⟩) := by decide
private theorem resumed : observeRun 2 [false] [false] = some (some ⟨false,[1],1⟩) := by decide
private theorem rejected : observeRun 2 [false] [true] = some none := by decide
private theorem short : observeRun 2 [false,false] [false] = none := by decide

theorem same_bits (n : Nat) (w : Bits) (h : w.length ≤ n) :
    ((compiled id flipBit false n).lookup w h).test =
      ((compiled id flipBit true n).lookup w h).test :=
  (selected_recognition grammar _ _).trans (selected_recognition grammar _ _).symm

private theorem changed :
    observeRun 2 [false] [false] ≠
      observe (compiled id flipBit true 2) [false] [false] := by decide

end PrefixTrial

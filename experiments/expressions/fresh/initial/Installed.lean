import AuthorFile_Peel

open Projects.P_Peel Starter
namespace Installed

def wanted (y : Word) : Word → Word
  | [] => y ++ y
  | [h] => y ++ [h]
  | h :: k :: u => u ++ ([h] ++ ([k] ++ (y ++ (k :: u))))

theorem selected (x y : Word) :
    entry_go.execute (x, y) = user_run Bool (user_values x y) user_selected := rfl

theorem installed_spec (x y result : Word) :
    entry_go.spec (x, y) result ↔ result = wanted y x := by
  cases x with
  | nil => rfl
  | cons h t => cases t <;> rfl

theorem installed (x y : Word) : entry_go.execute (x, y) = wanted y x :=
  (installed_spec x y _).mp (entry_go.correct (x, y))

theorem distinguish : entry_go.execute ([false,true], [true]) ≠
    entry_go.execute ([true,false], [true]) := by
  rw [installed, installed]
  decide

theorem reader : entry_go.parse = parsePair := rfl
theorem writer : entry_go.display = display := rfl
#print axioms selected
#print axioms installed_spec
#print axioms installed
#print axioms distinguish
#print axioms reader
#print axioms writer

end Installed

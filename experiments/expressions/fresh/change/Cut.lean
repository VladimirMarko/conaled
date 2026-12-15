import AuthorFile_Peel

open Projects.P_Peel Starter
namespace CutCheck

def scan (x y : Word) : Word → Word → Word
  | acc, [] => acc ++ x
  | acc, false :: rest => scan x y (acc ++ [false]) rest
  | acc, true :: [] => acc ++ y
  | acc, true :: h :: t => t ++ (acc ++ (h :: x))

def formula (x y acc w : Word) : Word :=
  List.casesOn (w.dropWhile Bool.not) ((acc ++ w) ++ x)
    fun _ suffix => List.casesOn suffix ((acc ++ w.takeWhile Bool.not) ++ y)
      fun h t => t ++ ((acc ++ w.takeWhile Bool.not) ++ (h :: x))

theorem formula_agrees (x y acc w : Word) : formula x y acc w = scan x y acc w := by
  induction w generalizing acc with
  | nil => simp [formula, scan]
  | cons b t ih =>
    cases b with
    | false =>
      rw [scan, ← ih]
      simp [formula, List.append_assoc]
    | true =>
      cases t <;> simp [formula, scan]

theorem selected (x y : Word) :
    entry_slice.execute (x, y) = user_run Bool (user_values x y) user_cutSelected := rfl

theorem installed_spec (x y result : Word) :
    entry_slice.spec (x, y) result ↔ result = scan x y [] (x ++ y) := by
  rw [← formula_agrees]
  rfl

theorem installed (x y : Word) : entry_slice.execute (x, y) = scan x y [] (x ++ y) :=
  (installed_spec x y _).mp (entry_slice.correct (x,y))

theorem reader : entry_slice.parse = parsePair := rfl
theorem writer : entry_slice.display = display := rfl
#print axioms formula_agrees
#print axioms selected
#print axioms installed_spec
#print axioms installed
#print axioms reader
#print axioms writer

end CutCheck

import Examples.FactoredQuery

set_option autoImplicit false
set_option warningAsError true
namespace FactorExamples
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Factor

def rowsFile := include_str "rows.theory"
def libraryFile := include_str "extension.theory"
def sparseFile := include_str "sparse.theory"
def routeFile := include_str "route.theory"

def getRows : Rows := [(("get",[0,1]),1), (("get",[1,1]),1)]

theorem with_rows : Certified rowsFile "pass" "client" :=
  sound _ _ _ (some getRows) (by decide +kernel)

theorem derived : Certified rowsFile "pass" "client" :=
  sound _ _ _ none (by decide +kernel)

theorem ordinary : Certified rowsFile "pass" "client" :=
  certify _ _ _ (by decide +kernel)

example : test rowsFile "pass" "client" (some []) = false := by decide +kernel

example : Certified rowsFile "pass" "client" :=
  (retry_iff _ _ _ []).mp (by decide +kernel)

theorem no_factor : ¬ Certified rowsFile "fail" "client" :=
  fun h => (by decide +kernel : test rowsFile "fail" "client" none ≠ true)
    ((derived_iff _ _ _).mpr h)

example : test rowsFile "strict" "client" (some getRows) = false := by decide +kernel

theorem loan : Certified libraryFile "supply" "loan" :=
  sound _ _ _ none (by decide +kernel)

example : test libraryFile "format" "loan" none = false := by decide +kernel

-- These edges satisfy the laws, but B escapes the first fiber.
example : test routeFile "ab" "pick" none = false := by decide +kernel

example : Certified routeFile "ac" "pick" :=
  sound _ _ _ none (by decide +kernel)

def proposal : Rows :=
  [(("seed",[]),4), (("flip",[4]),99), (("flip",[99]),4),
   (("blend",[4,4]),4), (("blend",[4,99]),99),
   (("blend",[99,4]),99), (("blend",[99,99]),4)]

theorem nested : Certified sparseFile "round" "nested" :=
  sound _ _ _ (some proposal) (by decide +kernel)

example : Certified sparseFile "round" "nested" :=
  sound _ _ _ none (by decide +kernel)

example : test sparseFile "broken" "nested" none = false := by decide +kernel

example : test sparseFile "round" "nested" (some ((("seed",[]),99) :: proposal)) = false := by
  decide +kernel

example : test sparseFile "round" "nested" (some ((("flip",[1]),99) :: proposal)) = true := by
  decide +kernel

/-- Extract observations from the same checked reader used for certification. -/
def inspect (source route program : String) : Option (List Nat) := do
  let .ok ⟨_, _, q⟩ := request source route program | none
  let o := view q.labels
  let value := fun x v => o (FirstOrderCompiler.eval (meaning q.source) q.term (((), x), v))
  return [q.limit 2, value 0 0, value 0 1, value 1 0, value 1 1]

-- The two inputs matter separately. Renaming away the shadowing let would be
-- harmless, but dropping its computation changes the entire first square.
example : inspect sparseFile "round" "nested" = some [0,99,4,4,99] := by decide +kernel
example : inspect sparseFile "round" "flat" = some [0,4,99,99,4] := by decide +kernel

def distinguishingRows : Bool :=
  match request rowsFile "fail" "client" with
  | .error _ => false
  | .ok ⟨_, σ, q⟩ =>
    let o := view q.labels
    let s : Symbol := ⟨"get", .binary⟩
    decide (s ∈ σ ∧ o 1 = o 2 ∧ o (applyTable q.source s (0,1)) = 1 ∧
      o (applyTable q.target s (0,2)) = 0)

example : distinguishingRows = true := by decide +kernel

end FactorExamples

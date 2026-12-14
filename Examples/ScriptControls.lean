import Examples.ScriptReplay

/-! A let binds the newest variable. The free input must move past it. -/
namespace SquareKit.FiniteTheory.Script.Controls
open FirstOrderCompiler

def x : Program [] := .var (.there .here)
def v : Program [] := .var .here

def law : LawFile.Law [] :=
  ⟨"unused", .letE v (.var (.there (.there .here))), x⟩

def exchanged := (axiomAt [law] 0).atTerms v x

example : exchanged.lhs = .letE x (.var (.there .here)) := rfl

example : exchanged.rhs = v := rfl

example : code exchanged.lhs ≠ code (.letE x (.var .here) : Program []) := by
  decide +kernel

/-- The chosen law also has a direct proof, independent of any declaration. -/
def direct : Equation.Proof (theory []) law.equation :=
  Equation.zero (.beta v (.var (.there (.there .here))))

example (m : Model n) (a b : Value n) : run m law.lhs a b = run m law.rhs a b :=
  LawFile.compiled m (fun k => Fin.elim0 k) direct a b

example : (exchanged.join exchanged.swap).toOption.map Done.uses =
    some ["unused", "unused"] := by decide +kernel

example : (exchanged.join exchanged).toOption.isNone := by decide +kernel

end SquareKit.FiniteTheory.Script.Controls

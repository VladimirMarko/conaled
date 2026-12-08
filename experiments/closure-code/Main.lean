import Examples.ClosureCode

open CategoricalCompiler Squares SquareKit
open Examples.ClosureCode

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Examples.ExecutableHigherOrder.meaning', which is 'noncomputable' -/
#guard_msgs in
def rejectedSemanticExecution (v : ArithmeticClient.V .base) : Nat :=
  v.decode Prod.fst Examples.ExecutableHigherOrder.meaning

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def rejectedSemanticInspector
    (f : ExecutableFunction.Function Examples.RecursiveCarrierComparison.OffImage.base
      Examples.RecursiveCarrierComparison.OffImage.base) : Nat × Bool :=
  (f.spec.out 1, false)

def showCost (t : ClosureCode.Trace) : String :=
  s!"steps={t.steps},create={t.creations},apply={t.applications},stored={t.stored},prim={t.primitiveCalls},tariff={t.primitiveCost},depth={t.height}"

def checked (k s x : Nat) : IO Nat := do
  let some (n, tag, tc, ta) := Caller.invoke 64 k s x | throw (IO.userError "fuel exhausted")
  let lean := ((Examples.ExecutableHigherOrder.IndependentCaller.closure k s).impl (x, false)).1
  unless n == k * (s + x) + 1 && n == lean && tag do
    throw (IO.userError "independent comparison failed")
  unless Caller.wrong false k s x == some (k*x+1+s) &&
      Caller.wrong true k s x == some (k*(1+x)+s) do
    throw (IO.userError "negative control implementation changed")
  IO.println s!"result={n}:{tag} lean={lean} wrong-order={k*x+1+s} wrong-capture={k*(1+x)+s}"
  IO.println s!"creation:{showCost tc}"
  IO.println s!"application:{showCost ta}"
  IO.println (Caller.inspectReturned k s)
  pure n

def main (args : List String) : IO Unit := do
  match args with
  | ["bench", count] =>
      let count := count.toNat!
      let start ← IO.monoNanosNow
      let mut checksum := 0
      for i in [:count] do
        let some (n, _, _, _) := Caller.invoke 64 3 4 (i % 100)
          | throw (IO.userError "benchmark fuel exhausted")
        checksum := checksum + n
      let elapsed := (← IO.monoNanosNow) - start
      IO.println s!"iterations={count} checksum={checksum} elapsed-ns={elapsed}"
  | [k, s, x] =>
      let _ ← checked k.toNat! s.toNat! x.toNat!
      unless (ArithmeticClient.runCase true).map Prod.fst == some 10 do
        throw (IO.userError "left branch")
      unless (ArithmeticClient.runCase false).map Prod.fst == some 21 do
        throw (IO.userError "right branch")
      unless ArithmeticClient.runLet.map Prod.fst == some 98 do
        throw (IO.userError "let")
      unless ArithmeticClient.runNested.map Prod.fst == some 19 do
        throw (IO.userError "nested application")
      unless ArithmeticClient.runShadow.map Prod.fst == some 12 do
        throw (IO.userError "shadowing")
      unless Caller.summary 0 3 4 5 == none do
        throw (IO.userError "fuel refusal")
      IO.println "nested=19 shadow=12 left=10 right=21 let=98 exhausted=none"
  | _ => throw (IO.userError "usage: run k s x | run bench iterations")

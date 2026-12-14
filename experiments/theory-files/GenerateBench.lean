import Examples.FactoredQuery

/-! Compare just the operation law, outside the file reader and range checks. -/
set_option autoImplicit false
set_option warningAsError true
namespace FactorBench
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Factor

def op : Symbol := ⟨"xor", .binary⟩

def parity {n : Nat} : View n := fun x => if x.val % 2 = 0 then 4 else 99

def model (n : Nat) (odd : Value n) : Model n :=
  let xs := List.finRange (n+1)
  [(op.name, xs.flatMap fun x => xs.map fun y => if parity x = parity y then 0 else odd)]

def left (n : Nat) : Model n := model n 1
def right (n : Nat) : Model n := model n (Fin.last n)

def identityView {n : Nat} : View n := fun x => x.val

def discover {n : Nat} (o : View n) (m : Model n) : Rows :=
  let labels := ((List.finRange (n+1)).map o).eraseDups
  let f := derive o m
  labels.flatMap fun a => labels.map fun b => ((op.name, [a,b]), f op (a,b))

def header (n : Nat) (obs target : String) := "import GenerateBench\nopen FactorBench SquareKit.FiniteTheory " ++
  "SquareKit.FiniteTheory.Factor\ntheorem checked : " ++
  s!"Chain [op] {obs} ({target} {n}) (left {n}) [] :=\n"

def emit (out : System.FilePath) (k : Nat) (distinct : Bool) : IO Unit := do
  let n := k - 1
  let m := left n
  let (obs, target, tag) := if distinct then ("identityView","left","Exact")
    else ("parity","right","")
  let o : View n := if distinct then identityView else parity
  let start ← IO.monoNanosNow
  let rows := discover o m
  let ready ← IO.monoNanosNow
  let intro := header n obs target
  let shared ← IO.monoNanosNow
  let direct := intro ++ s!"  by show Laws [op] {obs} (left {n}) ({target} {n}); decide +kernel\n"
  let base ← IO.monoNanosNow
  let derived := intro ++ s!"  chain (f := derive {obs} (left {n})) (by decide +kernel)\n"
  let auto ← IO.monoNanosNow
  let proposed := intro ++ s!"  chain (f := supplied {reprStr rows}) (by decide +kernel)\n"
  let done ← IO.monoNanosNow
  IO.println s!"carrier {k} {obs} construction {ready-start} ns generation (ns) header {shared-ready} direct {base-shared} derived {auto-base} supplied {done-auto}"
  for (name, text) in [("Direct",direct), ("Derived",derived), ("Supplied",proposed)] do
    let fixture := s!"{tag}{name}{k}"
    IO.FS.writeFile (out / s!"{fixture}.lean") (text.replace "checked" s!"checked{fixture}")

end FactorBench

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  for size in [2,4,6,8] do
    FactorBench.emit out size false
    FactorBench.emit out size true

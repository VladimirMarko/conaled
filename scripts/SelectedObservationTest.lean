import Examples.SelectedObservation

open OracleComputation OracleComputation.SelectedObservation Examples.SelectedObservation

/-- A lowering rejection and an unfinished bounded run have distinct result types. -/
def runAt (primitive : Option Nat.Partrec.Code) (e : Source Unit .nat)
    (bound input : Nat) : Except String (Option Nat) :=
  match Source.lower primitive e with
  | none => .error "missing query implementation"
  | some q => .ok (observe bound q input)

def main : IO Unit := do
  let a := runAt none first 20 2
  let b := runAt none composed 20 2
  let c := runAt none second 20 2
  let d := runAt (some effectivePrimitive.implementation) second 20 2
  let early := runAt none first 0 2
  unless a == .ok (some 3) && b == .ok (some 4) &&
      c == .error "missing query implementation" && d == .ok (some 4) &&
      early == .ok none do
    throw (IO.userError "observation lowering or bounded execution mismatch")
  unless (capturedFirst 2).value == 3 && (dependentPayload 2).value == 0 &&
      ExistingClient.fifo.value == some 3 do
    throw (IO.userError "selected existing observation mismatch")
  let selectedLeft := match ExistingClient.parser.value with
    | .yes (.inl _) => true
    | _ => false
  unless selectedLeft do throw (IO.userError "selected parser witness was lost")
  let changed := Source.bind (fun _ : Unit => Scalar.query input) first
  unless Source.needsQuery changed do throw (IO.userError "substitution hid a query")
  -- Raw code is not correctness evidence: this supplied oracle implements zero, not plus two.
  unless runAt (some .zero) second 20 2 == .ok (some 0) do
    throw (IO.userError "wrong-primitive control did not discriminate")
  IO.println "first=3 composed=4 missing=query effective=4 early=unknown closure=3 dependent=0 fifo=3 parser=left changed=query wrong-primitive=0"

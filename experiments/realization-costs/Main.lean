import Trial

open RealizationCosts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance : Inhabited IntervalAnalysis.Interval := ⟨⟨0,0⟩⟩
instance : Inhabited (StackMachine.Program StackMachine.RealizationExamples.Prim
    (FirstOrderCompiler.context [.base]) [.base] .base [.base]) :=
  ⟨Stack.direct (Stack.source 0) [.base]⟩

def emit (fields : List (String × Lean.Json)) : IO Unit :=
  IO.println (Lean.Json.mkObj fields).compress

def boxJson (x : IntervalAnalysis.Interval) : Lean.Json :=
  Lean.toJson [toString x.lo, toString x.hi]
def recordJson (x : Option Selection.Record) : Lean.Json :=
  match x with
  | none => Lean.Json.null
  | some (k, tag) => Lean.toJson [toString k, toString tag]
def recordsJson (xs : List Selection.Record) : Lean.Json :=
  Lean.toJson (xs.map fun (k, tag) => [toString k, toString tag])

def clock (mode : String) : IO Nat :=
  if mode == "measure" then IO.monoNanosNow
  else if mode == "allocation" then IO.getNumHeartbeats else pure 0
def metric (mode phase : String) : String :=
  phase ++ if mode == "allocation" then "_small_allocations" else "_ns"

def stackCase (arm : String) (n batch apps : Nat) (mode : String) : IO Unit := do
  let t := Stack.source n
  let sourceRef ← IO.mkRef t
  let make := if arm == "erased" then Stack.erased
    else if arm == "indexed" then Stack.indexed
    else if arm == "original" then Stack.original else Stack.direct
  -- Force typed program generation, then keep the exact artifacts for execution.
  let start ← clock mode
  let mut programs := #[]
  for _ in [:batch] do
    let term ← sourceRef.get
    programs := programs.push (make term [.base])
  let ready ← clock mode
  let mut sum := 0
  for i in [:apps] do
    let p := programs[i % batch]!
    let out := StackMachine.run StackMachine.RealizationExamples.execute p (((), i), (99, ()))
    sum := sum + out.1 + out.2.1
  let done ← clock mode
  let p := programs[0]!
  let result := StackMachine.run StackMachine.RealizationExamples.execute p (((), 7), (99, ()))
  emit [("family", Lean.toJson "stack"), ("arm", Lean.toJson arm),
    (metric mode "setup", Lean.toJson (ready-start)), (metric mode "apply", Lean.toJson (done-ready)),
    ("checksum", Lean.toJson sum), ("result", Lean.toJson [result.1,result.2.1]),
    ("listing", Lean.toJson (StackMachine.listing StackMachine.RealizationExamples.names p))]

def captureCase (arm : String) (c batch apps : Nat) (mode : String) : IO Unit := do
  let maker := if arm == "erased" then Interval.erased IntervalAnalysis.HigherOrder.capturedLambda
    else if arm == "indexed" then Interval.indexed IntervalAnalysis.HigherOrder.capturedLambda
    else Interval.direct IntervalAnalysis.HigherOrder.capturedLambda
  let twice := (Interval.direct IntervalAnalysis.HigherOrder.iterateTwice) ()
  let C : IntervalAnalysis.Interval := ⟨c,c+1⟩
  let envRef ← IO.mkRef C
  let I : IntervalAnalysis.Interval := ⟨-1,2⟩
  let start ← clock mode
  let mut fs : Array (IntervalAnalysis.Interval → IntervalAnalysis.Interval) := #[]
  for _ in [:batch] do
    let env ← envRef.get
    fs := fs.push (twice (maker ((), env)))
  let ready ← clock mode
  let mut sum : ℚ := 0
  for i in [:apps] do
    let out := fs[i % batch]! I
    sum := sum + out.lo + out.hi
  let done ← clock mode
  emit [("family", Lean.toJson "capture"), ("arm", Lean.toJson arm),
    (metric mode "setup", Lean.toJson (ready-start)), (metric mode "apply", Lean.toJson (done-ready)),
    ("checksum", Lean.toJson (toString sum)), ("result", boxJson (fs[0]! I)),
    ("reversed", boxJson (fs[0]! ⟨2,-1⟩))]

def compositionCase (arm : String) (n batch apps : Nat) (mode : String) : IO Unit := do
  let depthRef ← IO.mkRef n
  let start ← clock mode
  let mut fs : Array (IntervalAnalysis.Interval → IntervalAnalysis.Interval) := #[]
  for _ in [:batch] do
    let depth ← depthRef.get
    let f := if arm == "erased" then (Interval.erasedChain depth).value
      else if arm == "indexed" then (Interval.indexedChain depth).value else Interval.directChain depth
    fs := fs.push f
  let ready ← clock mode
  let mut sum : ℚ := 0
  for i in [:apps] do
    let out := fs[i % batch]! ⟨-1,2⟩
    sum := sum + out.lo + out.hi
  let done ← clock mode
  emit [("family", Lean.toJson "composition"), ("arm", Lean.toJson arm),
    (metric mode "setup", Lean.toJson (ready-start)), (metric mode "apply", Lean.toJson (done-ready)),
    ("checksum", Lean.toJson (toString sum)), ("result", boxJson (fs[0]! ⟨-1,2⟩))]

def selectionCase (family arm : String) (n shape queries apps offset : Nat)
    (expensive big : Bool) (mode : String) : IO Unit := do
  let xs := Selection.input n shape
  let k := Selection.key expensive big
  let d := fun r : Selection.Record => r.1 - Int.ofNat offset
  let inputRef ← IO.mkRef xs
  if family == "selection" then
    let f := if arm == "erased" then Selection.genericErased k d
      else if arm == "indexed" then Selection.genericIndexed k d
      else if arm == "select" then Selection.genericSelect k d
      else if arm == "cached" then Selection.genericCached k d else Selection.genericSort k d
    let start ← clock mode
    let out := f xs
    let first := out.map (fun r => r.1 + Int.ofNat r.2) |>.getD 0
    let ready ← clock mode
    let mut check : Int := 0
    for _ in [:apps] do
      let input ← inputRef.get
      let r := f input
      check := check + (r.map (fun r => r.1 + Int.ofNat r.2)).getD 0
    let done ← clock mode
    emit [("family", Lean.toJson family), ("arm", Lean.toJson arm),
      (metric mode "first", Lean.toJson (ready-start)),
      (metric mode "apply", Lean.toJson (done-ready)),
      ("first_checksum", Lean.toJson (toString first)), ("checksum", Lean.toJson (toString check)),
      ("result", recordJson out)]
  else
    let start ← clock mode
    let mut retained : Array (Option Selection.Record × List Selection.Record) := #[]
    for _ in [:apps] do
      let input ← inputRef.get
      let selected := if arm == "select-sort" then Selection.genericSelect k d input else none
      let sorted : List Selection.Record := (Applications.Sorting.Head.sorting k d).value input
      let head := if arm == "select-sort" then selected else sorted.head?
      retained := retained.push (head,sorted)
    let ready ← clock mode
    let mut sum : Int := 0
    for (head,sorted) in retained do
      for _ in [:queries] do
        sum := sum + (head.map Prod.fst).getD 0
        for r in sorted do
          sum := sum + r.1 + Int.ofNat r.2
    let done ← clock mode
    let (head,sorted) := retained[0]!
    emit [("family", Lean.toJson family), ("arm", Lean.toJson arm),
      (metric mode "setup", Lean.toJson (ready-start)), (metric mode "apply", Lean.toJson (done-ready)),
      ("checksum", Lean.toJson (toString sum)), ("result", recordJson head),
      ("sorted", if mode == "check" then recordsJson sorted else Lean.Json.null)]

def timedBridge (arm : String) (n batch apps : Nat) (mode : String) : IO Unit := do
  let captureRef ← IO.mkRef n
  let start ← clock mode
  let mut fs : Array ((Nat × Bool) → (Nat × Bool)) := #[]
  for _ in [:batch] do
    let captured ← captureRef.get
    if arm == "old" then
      let f := Bridge.oldTwice (Bridge.oldCapture captured false)
      fs := fs.push (Bridge.oldApply f)
    else
      let f := Bridge.newTwice (Bridge.newCapture captured false)
      fs := fs.push (Bridge.newApply f)
  let ready ← clock mode
  let mut sum := 0
  for i in [:apps] do
    let r := fs[i % batch]! (i,true)
    sum := sum + r.1 + if r.2 then 1 else 0
  let done ← clock mode
  let r := fs[0]! (5,true)
  emit [("family", Lean.toJson "carriers"), ("arm", Lean.toJson arm),
    (metric mode "setup", Lean.toJson (ready-start)), (metric mode "apply", Lean.toJson (done-ready)),
    ("checksum", Lean.toJson sum), ("result", Lean.toJson [toString r.1,toString r.2])]

def componentCase (arm : String) (n shape apps offset : Nat)
    (expensive big : Bool) (mode : String) : IO Unit := do
  let xs := Selection.input n shape
  let k := Selection.key expensive big
  let d := fun r : Selection.Record => r.1 - Int.ofNat offset
  let decoded := xs.map d
  let inputRef ← IO.mkRef xs
  let decodedRef ← IO.mkRef decoded
  let start ← clock mode
  let mut sum : Int := 0
  for _ in [:apps] do
    if arm == "decode" then
      let input ← inputRef.get
      for r in input do sum := sum + d r
    else
      let input ← decodedRef.get
      for x in input do sum := sum + k x
  let done ← clock mode
  emit [("family", Lean.toJson "components"), ("arm", Lean.toJson arm),
    (metric mode "apply", Lean.toJson (done-start)), ("checksum", Lean.toJson (toString sum))]

def countCase (n shape : Nat) (expensive big : Bool) : IO Unit := do
  let xs := Selection.input n shape
  let score := Selection.key expensive big ∘ Selection.decode
  let old := Resources.CachedSortingHead.oldMeasured score xs
  let cached := Resources.CachedSortingHead.measured score xs
  emit [("family", Lean.toJson "counts"), ("old", Lean.toJson [old.2.1,old.2.2]),
    ("cached", Lean.toJson [cached.2.1,cached.2.2]),
    ("old_result", recordJson old.1), ("cached_result", recordJson cached.1)]

def allocationControl (n : Nat) : IO Unit := do
  let input ← IO.mkRef (17 : Nat)
  let before ← IO.getNumHeartbeats
  let mut retained : Array (Nat × Nat) := #[]
  for i in [:n] do
    let x ← input.get
    retained := retained.push (x,i)
  let after ← IO.getNumHeartbeats
  let sum := retained.foldl (fun acc p => acc + p.1 + p.2) 0
  emit [("family", Lean.toJson "allocation-control"),
    ("small_allocations", Lean.toJson (after-before)), ("checksum", Lean.toJson sum)]

def bridgeCase (n x : Nat) : IO Unit := do
  let r := Examples.RecursiveCarrierComparison.runCaptured n x
  let p := Examples.RecursiveCarrierComparison.runPrimitive n x
  emit [("family", Lean.toJson "bridge"), ("captured", Lean.toJson [toString r.1,toString r.2]),
    ("primitive", Lean.toJson [toString p.1,toString p.2]),
    ("twice", Lean.toJson (Examples.RecursiveCarrierComparison.runTwice n x)),
    ("decoder", Lean.toJson (Examples.RecursiveCarrierComparison.runChosenDecoder n x)),
    ("left", Lean.toJson (Examples.RecursiveCarrierComparison.runCase true)),
    ("right", Lean.toJson (Examples.RecursiveCarrierComparison.runCase false)),
    ("let", Lean.toJson Examples.RecursiveCarrierComparison.runLet)]

def main (args : List String) : IO Unit := do
  let family := args[0]?.getD "stack"
  let arm := args[1]?.getD "direct"
  let n := (args[2]?.getD "8").toNat!
  let shape := (args[3]?.getD "0").toNat!
  let expensive := args[4]?.getD "0" == "1"
  let big := args[5]?.getD "0" == "1"
  let batch := (args[6]?.getD "1000").toNat!
  let mode := args[7]?.getD "check"
  let apps := (args[8]?.getD "10000").toNat!
  let offset := (args[9]?.getD "10").toNat!
  if batch == 0 then throw (IO.userError "batch must be positive")
  if apps == 0 then throw (IO.userError "applications must be positive")
  match family with
  | "stack" => stackCase arm n batch apps mode
  | "capture" => captureCase arm n batch apps mode
  | "composition" => compositionCase arm n batch apps mode
  | "selection" | "reuse" => selectionCase family arm n shape batch apps offset expensive big mode
  | "carriers" => timedBridge arm n batch apps mode
  | "components" => componentCase arm n shape apps offset expensive big mode
  | "counts" => countCase n shape expensive big
  | "allocation-control" => allocationControl n
  | "bridge" => bridgeCase n shape
  | _ => throw (IO.userError "unknown family")

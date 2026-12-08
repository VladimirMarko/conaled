import Examples.ObservationFrontend

open Examples.ObservationFrontend

def renderRecord : Option Record → String
  | none => "none"
  | some (k, payload) => s!"{k}:{payload}"

def renderSide : Sum Unit Unit → String
  | .inl _ => "left"
  | .inr _ => "right"

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  IO.println s!"direct={direct} named={namedProjection n} nested={nested n} let={localBinding n} composed={composed n}"
  IO.println s!"closure={captured n 5} dependent={dependentValue n} sealed={repaired n} primitive={secondWithPrimitive n}"
  IO.println s!"horizontal={horizontal n} vertical={vertical n} oracle-first={oracleFirst n} realized={realizedComposition n}"
  let closure := recursiveCaptured n 5
  IO.println s!"recursive={closure.1}:{closure.2}"
  let k : Int := Int.ofNat n
  let xs : List Record := [(0, "low"), (k, "first"), (k, "second")]
  IO.println s!"selection={renderRecord (sortThenHead xs)} empty={renderRecord (sortThenHead [])} singleton={renderRecord (sortThenHead [(k, "only")])}"
  IO.println s!"sorted={repr (retainedSort xs)}"
  let box := relational ⟨-1, 2⟩
  IO.println s!"interval={box.lo}:{box.hi}"
  IO.println s!"rich={richInspection Examples.RecursiveCarrierComparison.OffImage.oldZero}:{richInspection Examples.RecursiveCarrierComparison.OffImage.oldIdentity}"
  let l := Examples.ObservationExtension.FIFO.leftState
  let r := Examples.ObservationExtension.FIFO.rightState
  IO.println s!"fifo={repr (Extension.contents l)}:{repr (Extension.rotated l)} stronger={renderSide (Extension.reveal l)}:{renderSide (Extension.reveal r)}"

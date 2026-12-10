import Examples.ClosurePersistence

/-! Native completed-artifact adapter. Save and load are separate invocations.
Load reconstructs from bytes and does not select a fixture by name. -/
open Examples.ClosurePersistence SquareKit.ClosurePersistence

private def fixture : String → Option (V (.arr .base .base))
  | "caller" => (Examples.ClosureCode.Caller.returned 3 4).map Prod.fst
  | "caller2" => (Examples.ClosureCode.Caller.returned 5 2).map Prod.fst
  | "swapped" => some swapped
  | "reversed" => some reversed
  | "shadowed" => some shadowed
  | "nested" => some nested
  | "tag-false" => some tagFalse
  | _ => none

private def errorName : Error → String
  | .version => "version"
  | .primitive => "primitive"
  | .malformed => "malformed"
  | .truncated => "truncated"
  | .typeMismatch => "type-mismatch"
  | .outOfBounds => "out-of-bounds"
  | .resource => "decode-resource"
  | .trailing => "trailing"

private def emitResult (f : V (.arr .base .base)) (x fuel : Nat) : IO UInt32 := do
  match invoke f x fuel with
  | none =>
      IO.println "execution-fuel-exhausted"
      return 3
  | some (y, tr) =>
      IO.println s!"ok {y.1} {y.2} {reprStr tr}"
      return 0

private def writeArtifact (path : System.FilePath) (f : V (.arr .base .base)) : IO Unit := do
  let bytes := artifact f
  IO.FS.writeBinFile path ⟨bytes.toArray⟩
  IO.println s!"saved {bytes.length}"

private def loadArtifact (path : System.FilePath) (maxBytes depth : Nat) :
    IO (Except Error (V (.arr .base .base))) := do
  let bytes ← IO.FS.readBinFile path
  return reload bytes.data.toList maxBytes depth

def main (args : List String) : IO UInt32 := do
  match args with
  | ["save", name, path] =>
      match fixture name with
      | none => IO.eprintln "unknown fixture"; return 64
      | some f => writeArtifact path f; return 0
  | ["invoke", name, x, fuel] =>
      match fixture name, x.toNat?, fuel.toNat? with
      | some f, some x, some fuel => emitResult f x fuel
      | _, _, _ => IO.eprintln "invalid fixture or natural argument"; return 64
  | ["load", path, x, fuel, maxBytes, depth] =>
      match x.toNat?, fuel.toNat?, maxBytes.toNat?, depth.toNat? with
      | some x, some fuel, some maxBytes, some depth =>
          match ← loadArtifact path maxBytes depth with
          | .error e => IO.println s!"error {errorName e}"; return 2
          | .ok f => emitResult f x fuel
      | _, _, _, _ => IO.eprintln "invalid natural argument"; return 64
  | ["resave", input, output] =>
      match ← loadArtifact input 65536 1024 with
      | .error e => IO.println s!"error {errorName e}"; return 2
      | .ok f => writeArtifact output f; return 0
  | _ =>
      IO.eprintln "usage: save FIXTURE FILE | invoke FIXTURE X FUEL | load FILE X FUEL MAX_BYTES DEPTH | resave INPUT OUTPUT"
      return 64

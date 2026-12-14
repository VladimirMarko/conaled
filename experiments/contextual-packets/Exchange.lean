import Examples.ContextualExchange

/-! Render two open substitution problems for the unchanged LF signature.
The claimed packet and the actual substitution application are separate. -/
namespace SquareKit.ContextualPacket.Exchange

private def context (n : Nat) : String :=
  String.intercalate ", " ((List.range n).map fun i => s!"v{i} : idx")

private def index {n : Nat} : Index n → String
  | .var i => s!"v{i.rev.val}"
  | .succ x => s!"(succ {index x})"
  | .twice x => s!"(twice {index x})"

private def packet : {n : Nat} → Body n → String
  | _, .standard x => s!"(standard {index x})"
  | _, .last x => s!"(lastPacket {index x})"
  | n, .bind x b => s!"(bind {index x} (\\v{n}. {packet b}))"

private def actual (name : String) (choose : Select) (result : Body 2) : String :=
  match h : nested choose with
  | .bind x b =>
    let ctx := context 2
    let images := String.intercalate ", " ((List.finRange 2).reverse.map fun i => index (swap i))
    String.intercalate "\n" [
      s!"rec {name} : [{ctx} |- tag {packet result}] =",
      "  / total /",
      s!"  under [{ctx}] [{ctx}] $[{ctx} |- {images}]",
      s!"    [{ctx} |- {index x}] [{context 3} |- {packet b}]",
      ";"]
  | .standard _ => nomatch h
  | .last _ => nomatch h

/-- Pin both sides of each concrete exchange. These are checks on
generated text, independent of Beluga's own conversion test. -/
private def expected (name leaf : String) : String :=
  "rec " ++ name ++ " : [v0 : idx, v1 : idx |- tag (bind v1 (\\v2. (bind v2 (\\v3. (" ++
    leaf ++ " (succ v0))))))] =\n  / total /\n" ++
  "  under [v0 : idx, v1 : idx] [v0 : idx, v1 : idx] $[v0 : idx, v1 : idx |- v1, v0]\n" ++
  "    [v0 : idx, v1 : idx |- v0] [v0 : idx, v1 : idx, v2 : idx |- (bind v2 (\\v3. (" ++
    leaf ++ " (succ v1))))]\n;"

private theorem text_old : actual "exchangeOld" .standard ((nested .standard).subst swap) =
    expected "exchangeOld" "standard" := by decide +kernel

private theorem text_last : actual "exchangeLast" .last ((nested .last).subst swap) =
    expected "exchangeLast" "lastPacket" := by decide +kernel

private def generate (result : Body 2) : String :=
  String.intercalate "\n" [
    include_str "Packets.bel",
    "rec exchangeZero : [ |- tag (standard zero)] =",
    "  / total /",
    "  [ |- mark (standard zero)]",
    ";",
    actual "exchangeOld" .standard ((nested .standard).subst swap),
    actual "exchangeLast" .last result, ""]

def writeCases (out : System.FilePath) : IO Unit := do
  IO.FS.writeFile (out / "Good.bel") (generate ((nested .last).subst swap))
  IO.FS.writeFile (out / "Capture.bel") (generate captured)
  IO.FS.writeFile (out / "Choice.bel") (generate (resolved .standard))
  IO.FS.writeFile (out / "Short.bel") (generate shortened)

end SquareKit.ContextualPacket.Exchange

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected output directory")
  SquareKit.ContextualPacket.Exchange.writeCases out

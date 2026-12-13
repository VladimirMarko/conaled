import Examples.LanguagePacket

open SquareKit SquareKit.LanguagePacket SquareKit.DependentTheoryMaps
open SquareKit.DependentPairTheoryTransport SquareKit.DependentPairSharedFragment

/- Names are CLI tokens. A binding stores the already resolved right hand
side, so later shadowing cannot capture earlier references. -/
private def resolve (env : List (String × Input)) (pos : Nat) (name : String) :
    Except String Input :=
  match env.lookup name with
  | some e => .ok e
  | none => .error s!"token {pos}: unknown name {name}"

private def body (env : List (String × Input)) (pos : Nat) :
    List String → Except String Input
  | ["second", name] => resolve env (pos+1) name
  | "second" :: _ :: _ :: _ => .error s!"token {pos+2}: unexpected trailing input"
  | "let" :: name :: op :: arg :: rest => do
    let f ← match op with
      | "succ" => pure IndexTerm.successor
      | "double" => pure IndexTerm.double
      | _ => throw s!"token {pos+2}: expected succ or double"
    let e ← resolve env (pos+3) arg
    body ((name, f e) :: env) (pos+4) rest
  | _ => .error s!"token {pos}: expected let NAME OP NAME or second NAME"

private def parse : List String → Except String Input
  | "input" :: name :: rest => body [(name, .var m)] 3 rest
  | _ => .error "token 1: expected input NAME"

private def expression : Input → String
  | .var _ => "(.var m)"
  | .successor e => s!"(.successor {expression e})"
  | .double e => s!"(.double {expression e})"

private def render : {p : Phase} → {t : Tag} → Code p t → String
  | _, _, .load _ => "$0"
  | _, _, .successor c => s!"succ({render c})"
  | _, _, .double c => s!"double({render c})"
  | _, _, .pack c => s!"pack({render c})"
  | _, _, .split c => s!"split({render c})"
  | _, _, .pair c => s!"pair({render c})"
  | _, _, .project c => s!"project({render c})"
  | _, _, .etaPair c => s!"etaPair({render c})"
  | _, _, .etaProject c => s!"etaProject({render c})"

private def instruction : {a b : FirstOrderCompiler.Ty} → Op a b → String
  | _, _, .succ => "SUCC"
  | _, _, .twice => "DOUBLE"

private def emit (e : Input) (n : Nat) (x : Packet) : IO Unit := do
  let term := expression e
  IO.println s!"-- resolved {render (Code.index .source e)}"
  IO.println s!"-- proof secondProof .source {term}"
  IO.println s!"-- target {render (emitted e)}"
  IO.println s!"-- instructions {String.intercalate " " (StackMachine.listing instruction (program e []))}"
  IO.println s!"-- index {x.1}, selected {x.2.val} : Fin {x.1+2}"
  IO.println "import Examples.LanguagePacket"
  IO.println "open SquareKit SquareKit.LanguagePacket SquareKit.DependentPairTheoryTransport"
  IO.println "open SquareKit.DependentPairSharedFragment"
  IO.println s!"example := DependentPairSharedClient.compiled_image (secondProof .source {term}) (fun _ => {n})"
  IO.println s!"example : result {term} {n} = some ⟨{x.1}, ⟨{x.2.val}, by decide⟩⟩ := replay _ _"

def main (args : List String) : IO UInt32 := do
  let value :: source := args | IO.eprintln "expected NAT and program"; return 1
  let some n := value.toNat? | IO.eprintln "expected NAT"; return 1
  match parse source with
  | .error msg => IO.eprintln msg; return 1
  | .ok e =>
    let some x := result e n | IO.eprintln "invalid machine packet"; return 2
    emit e n x
    return 0

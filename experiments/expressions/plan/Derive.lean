import Realization

open NamedRows Lean AuthorSource

def nodeText : {n : Nat} → Node n → String
  | _, .use id => s!"(.use `{id})"
  | _, .input b => s!"(.input {b})"
  | _, .here => ".here"
  | _, .outer x => s!"(.outer {nodeText x})"
  | _, .cat x y => s!"(.cat {nodeText x} {nodeText y})"
  | _, .bind x y => s!"(.bind {nodeText x} {nodeText y})"

def derivation : {n : Nat} → Node n → String
  | _, .use id => s!"Proof.{id}"
  | _, .input b => s!"(Realizes.input {b})"
  | _, .here => "Realizes.here"
  | _, .outer x => s!"(Realizes.outer {derivation x})"
  | _, .cat x y => s!"(Realizes.cat {derivation x} {derivation y})"
  | _, .bind x y => s!"(Realizes.bind {derivation x} {derivation y})"

def main : IO Unit := do
  let some es := readFile (← IO.FS.readBinFile "input.forms") | throw (IO.userError "parse")
  let .ok rs := NamedRows.select es | throw (IO.userError "selection")
  let rows := rs.map fun r => s!"⟨`{r.name}, {r.depth}, {nodeText r.expr}⟩"
  let mut out := "import Realization\nopen NamedRows\ndef picked : List Row := [\n  " ++
    String.intercalate ",\n  " rows ++ "]\n"
  for r in rs do
    out := out ++ s!"theorem Proof.{r.name} : Realizes picked (.use `{r.name}) {target r.name}.tree :=\n" ++
      s!"  Realizes.use (x := {nodeText r.expr}) rfl {derivation r.expr}\n"
  IO.FS.writeFile "Derived.lean" out

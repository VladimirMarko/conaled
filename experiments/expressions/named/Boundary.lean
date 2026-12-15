import UseTable

open AuthorSource NamedRows

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected sample")
  let src ← IO.FS.readFile file
  let checked := fun (s : String) => do
    let some es := readFile s.toUTF8 | throw (IO.userError "source")
    return es
  for n in [0,4,8] do
    let es ← checked (src.replace "local Letter row8" s!"local Letter row{n}")
    let t ← IO.monoNanosNow
    let .ok _ := ScopedFamily.selectProgram es | throw (IO.userError "tree failed")
    let a ← IO.monoNanosNow
    let .ok rs := NamedRows.select es | throw (IO.userError "rows failed")
    let b ← IO.monoNanosNow
    IO.println s!"depth {n} tree {a-t} rows {b-a} selected {rs.length}"
  let bad ← checked (src.replace "(outer (More Letter) inner)" "inner")
  let .error why := NamedRows.select bad | throw (IO.userError "scope change accepted")
  unless why == "AuthorText.user_reuse/right expected scope 2 at AuthorText.user_inner" do
    throw (IO.userError why)
  IO.println why
  for n in [124,125] do
    let mut prev := "xref"
    let mut rows := ""
    for i in [:n] do
      rows := rows ++ s!"(def chain{i} () Term {prev})\n"
      prev := s!"chain{i}"
    let es ← checked (src.replace "(def example () Term (local Letter row8"
      (rows ++ s!"(def example () Term (local Letter {prev}"))
    let .ok rs := NamedRows.select es | throw (IO.userError "row selection failed")
    match ScopedFamily.selectProgram es with
    | .error err =>
      unless n == 125 && err.endsWith "exceeded program depth" do throw (IO.userError err)
      IO.println s!"chain {n} rows {rs.length} ordinary {err.takeEnd 22}"
    | .ok _ =>
      unless n == 124 do throw (IO.userError "unexpected chain acceptance")
      IO.println s!"chain {n} rows {rs.length} ordinary ok"

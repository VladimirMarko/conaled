import Agreement
import AuthorFile_Alt

open Starter

abbrev Endpoint := AuthorProject.Entry (Word × Word) Word

def examine (entries : List Endpoint) (x y wanted : String) : IO Unit := do
  for entry in entries do
    match entry.parse [x,y] with
    | .ok p =>
      let result := entry.display (entry.execute p)
      unless result == wanted do
        throw (IO.userError s!"on {x} {y} expected {wanted}, obtained {result}")
    | .error why => throw (IO.userError why)

def reject (entries : List Endpoint) : IO Unit := do
  for entry in entries do
    for args in [["0"], ["1","0","1"], ["0102","0"], ["1","0102"]] do
      if let .ok _ := entry.parse args then
        throw (IO.userError s!"accepted invalid arguments {args}")

def original : List Endpoint :=
  [Peel.entry, Alternative.entry, Projects.P_Peel.entry_go, Projects.P_Alt.entry_peel]

def trials (path : String) (extra : List Endpoint) : IO Unit := do
  let mut count := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let ["", x, y, old, next, ""] := (line.splitOn "|").map String.trimAscii |>.map (·.toString)
      | continue
    if x == "x" || x == "---" then continue
    examine original x y old
    examine extra x y next
    count := count + 1
  unless count == 17 do throw (IO.userError s!"read {count} cases")
  reject (original ++ extra)
  IO.println s!"Passed {count} pairs and four rejections per entry across {original.length + extra.length} entries"

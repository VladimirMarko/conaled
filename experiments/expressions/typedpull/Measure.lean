import Offer
import Run
set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull
open FirstOrderCompiler StackMachine

def cells : (s : Ty) → V s → List Nat
  | .unit, _ => []
  | .base, n => [n]
  | .prod a b, (x,y) => cells a x ++ cells b y

def logCase {s t : Ty} (label : String) (k : Image s t) : IO Unit := do
  IO.println s!"setup {label} {k.initial.instructions} {k.tick.size}"
  IO.println (String.intercalate " " (listing literal k.initial))
  IO.println (String.intercalate " " (display k.tick))
  let mut a := k.beginAt
  IO.println s!"seed {cells (layout s t) a}"
  for _ in [:44] do
    let b := k.tick.execute denote test (((),a),())
    let route := String.ofList (b.2.route.map (fun i => if i then '1' else '0'))
    IO.println s!"step {b.2.cost} {route} {cells (result s t) b.1.1}"
    if b.1.1.1.1 = 0 then break
    a := b.1.1.2
  IO.println "finish"

def compare (label : String) (k : Offer) : IO Unit := do
  logCase (label ++ "-rich") (generate k.base)
  logCase (label ++ "-selected") (generate k.selected)

def measure : IO Unit := do
  logCase "direct-rich" (s := two) (t := two)
    ⟨Ordinary.startCode,(Ordinary.programBody 2 3).emit []⟩
  let small := StreamBlocks.generate 2 3 none
  logCase "direct-selected" (s := .base) (t := .base) ⟨small.initial,small.tick⟩
  compare "base" (baseline none)
  compare "stop" (baseline (some 3))
  compare "last" (baseline (some 4))
  compare "mixed" mixed
  compare "twice" repeated

#eval measure

end StreamBlocks.Pull

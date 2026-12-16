import Move
import Canonical

namespace Weaving
open SquareKit.Author SingleDraw

def observe (c : Machine) (input : Word) : Cell × Cell :=
  (run c [] [] input [] ()).1

def mainCase : IO Unit := do
  let old := assemble sig both.code sample
  let bad := assemble sig both.code (exchange.operations.act sample)
  let good := assemble sig moved.code (exchange.operations.act sample)
  for input in [[false,true,false,true], [true,true,false], [false,true], [false], []] do
    let expected := pack (value input)
    let other := pack (wrong input)
    unless observe old input == expected && observe good input == expected &&
        observe bad input == other do
      throw (IO.userError "binding disagreement")
    IO.println (repr (input,expected,other))
end Weaving

def main := Weaving.mainCase

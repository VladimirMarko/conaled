import Entry

open Trial Examples.Lexical PacketParser
set_option pp.explicit true in
#print selected
#print linked
#print future

def main : IO Unit := do
  IO.println (detail lookup)
  IO.println (repr (preference,selected,want,image))
  let cut := invoke (migrate (0,false)) (interruption.take 1)
  IO.println (repr cut)
  IO.println (repr (invoke cut.2 (interruption.drop 1)))
  IO.println (repr (invoke (migrate (1,false)) (interruption.drop 1)))

open LanguageWitnesses.ParserSession SquareKit.FiniteService PacketReplay

def probe (t : Bool) (m : Mode) (w : Word) (b : Bool) (is : List Request) :=
  let actual := invoke (migrate (CommandChange.phase w,b)) is
  let answer := fun x => if x = [true,false] then
      some (false,match m with | .branch => false | .exact => t)
    else none
  let expected := run (oracle answer) (w,b) is
  decide ((actual.1,restore actual.2) =
    (expected.1,CommandChange.phase expected.2.1,expected.2.2))

def samples : List (List Request) :=
  [[],interruption,interruption.drop 1,[.inspect,.finish,.inspect],
   [.feedChunk [false,true] 1,.feedChunk [true] 0,.finish],
   [.feedChunk [true,false] 2,.feedChunk [false] 1]]

def sweep (t : Bool) (m : Mode) :=
  [[],[true],[true,false],[false]].all fun w =>
    [false,true].all fun b => samples.all (probe t m w b)

#guard sweep selected want

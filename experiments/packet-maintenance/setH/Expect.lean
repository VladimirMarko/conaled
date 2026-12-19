import Entry

namespace HeldH
open Trial Examples.Lexical PacketParser PacketReplay LanguageWitnesses.ParserSession

#guard detail Trial.lookup ==
  "extra:Provider/second@1 local.entry=->pick local.pick=- order=canary,extra,base canary.pick=- extra.pick=Provider/second@1"
#guard overlay == some false
#guard table (.entry (.provider "base") "pick") == .direct "Provider" "first" 1
#guard preference == some false
#guard selected == false
#guard want == Mode.exact

def filled : Table
  | .entry (.provider "canary") "pick" => .direct "Provider" "first" 1
  | k => table k

#guard ((resolve 8 [] "entry").run filled).1 ==
  .found (.provider "canary") "Provider" "first" 1

example : Linked false false .exact Trial.image := Trial.linked
example : Checks (PacketParser.Quotient.packet false) .branch .branch Trial.image := by decide
example : ¬ Linked false true .branch Trial.image := by decide
example : ¬ Linked true true .exact Trial.image := by decide
example : Linked true true .exact installed := by decide

def pairs : List (Raw × Raw) :=
  [((0,false),(2,true)), ((1,false),(0,true)), ((2,false),(1,true)),
   ((3,false),(3,true)), ((97,false),(97,true)),
   ((0,true),(0,false)), ((1,true),(2,false)), ((2,true),(1,false)),
   ((3,true),(3,false)), ((97,true),(97,false))]

#guard pairs.all fun (r,f) =>
  (save r).fields == f && (migrate r).fields == f && restore ⟨f⟩ == r

example (s : Saved) : save (restore s) = s := Trial.repack s
example (s : Saved) (xs ys : List Request) :
    invoke s (xs ++ ys) =
      let a := invoke s xs
      let b := invoke a.2 ys
      (a.1 ++ b.1, b.2) := Trial.resumeTwice s xs ys

def hit : PacketReplay.Answer := some (false,false)
def tailRun := invoke (migrate (1,false)) (interruption.drop 1)
def stale := invoke ⟨(1,false)⟩ (interruption.drop 1)

#guard invoke (migrate (0,false)) (interruption.take 1) ==
  ([(none,[false],.exhausted)],⟨(0,true)⟩)
#guard tailRun ==
  ([(none,[],.waiting),(none,[false],.exhausted),(hit,[],.waiting),
    (hit,[],.finished),(hit,[true],.finished)],⟨(1,false)⟩)
#guard restore tailRun.2 == (2,true)
#guard restore ⟨(1,false)⟩ == (2,true)
#guard stale ==
  ([(hit,[],.finished),(hit,[false],.finished),(hit,[false],.finished),
    (hit,[],.finished),(hit,[true],.finished)],⟨(1,false)⟩)
#guard stale.1 != tailRun.1 && stale.2 == tailRun.2
#guard invoke (migrate (1,true)) [.feedChunk [false] 1] ==
  ([(none,[false],.finished)],⟨(2,false)⟩)

end HeldH

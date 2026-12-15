import Examples.VariantCheck

namespace ProjectReadings

open SquareKit.Author VariantCheck

abbrev Detail := Fin 4
abbrev Alarm := Fin 2

def parse : List String → Except String Detail
  | ["0"] => .ok 0
  | ["1"] => .ok 1
  | ["2"] => .ok 2
  | ["3"] => .ok 3
  | _ => .error "expected one reading from 0 to 3"

def display (x : Alarm) := toString x.val

def program : Raw sig Unit :=
  .app Symbol.inspectBoth fun _ =>
    .app Symbol.change fun _ => .var (.inr (.inr ()))

def detailed (env : Unit → Detail) :=
  meaningOf sig Detail (actions inspectBoth swap) Unit env program

def coarse (env : Unit → Detail) :=
  meaningOf sig Alarm (actions sample id) Unit (report ∘ env) program

def Meets (env : Unit → Detail) (answer : Alarm) := answer = coarse env

end ProjectReadings

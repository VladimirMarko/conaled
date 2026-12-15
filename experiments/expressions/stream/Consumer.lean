import Service
import Examples.ProjectWords
import Examples.ProjectEntry

namespace PrefixTrial

def parse : List String → Except String Request
  | [budget,first,second] => do
    let some n := budget.toNat? | throw "expected a natural depth"
    let some u := ScopedWords.parseWord first | throw "expected a prefix of bits"
    let some v := ScopedWords.parseWord second | throw "expected a suffix of bits"
    return ⟨n,u,v⟩
  | _ => .error "expected a depth, prefix and suffix"

def displayRun : Option (Option Record) → String
  | none => "exhausted"
  | some none => "rejected"
  | some (some x) =>
    let side := if x.right then "right" else "left"
    s!"{side} factors {x.factors} last {x.finalSize}"

def showResult (a : Result) : String :=
  let r := a.1
  let remaining := r.budget - r.prefixBits.length
  s!"prefix {displayRun (ask a [])}, remaining {remaining}\nresume {displayRun (ask a r.suffixBits)}"

def execute (r : Request) := deliver (compiled id flipBit false) r

def Spec (r : Request) (a : Result) := a = fromStart (decideWord id flipBit false) r

def entry : AuthorProject.Entry Request Result :=
  ⟨execute,Spec,delivered id flipBit false,parse,showResult⟩

end PrefixTrial



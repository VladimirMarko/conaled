import Consumer

namespace Pulse
open PrefixTrial

def start : Fin 3 := 0

def move (count : Fin 3) (bit : Bool) : Fin 3 :=
  if bit then start else ⟨(count.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def choose (count : Fin 3) : Bool := count == 1

def run (r : Request) : Result := deliver (compiled choose move start) r

def expected (r : Request) : Result := fromStart (decideWord choose move start) r

theorem law (r : Request) : run r = expected r := delivered choose move start r

def entry : AuthorProject.Entry Request Result :=
  ⟨run, fun r a => a = expected r, law, parse, showResult⟩

end Pulse

def main := AuthorProject.run Pulse.entry

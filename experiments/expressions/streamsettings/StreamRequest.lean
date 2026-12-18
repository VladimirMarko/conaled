import Offer

set_option autoImplicit false
set_option warningAsError true

namespace Reading
open StreamBlocks StreamBlocks.Pull FirstOrderCompiler

def replacement : Offer := ⟨rapid 2,twin 3,keep⟩

inductive Provider where
  | twin | rapid

def Provider.offer : Provider → Offer
  | .twin => baseline none
  | .rapid => replacement

variable {a b : Ty}

def deliver (i : Image a b) (slices : List Nat) :=
  (slices.foldl (Pulls.resume (sticky i.step)) ([],some i.beginAt)).1

def execute (p : Provider) := deliver (Pull.generate p.offer.selected) [6,0,1,7]

def charge (i : Image a b) :=
  (i.tick.execute denote test (((),i.beginAt),())).2.cost

def prices (p : Provider) :=
  (charge (Pull.generate p.offer.base),charge (Pull.generate p.offer.selected))

def evidence (p : Provider) :=
  let c := p.offer.left
  let after := fun z => total (applyTo c.rich.update z)
  (decide (c.a.x+c.b.x = c.a.y+c.b.y),after (0,1),after (1,0))

end Reading

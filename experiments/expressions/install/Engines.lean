import Interface
import JointPull

set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
open StreamBlocks StreamBlocks.Pull FirstOrderCompiler

@[instance_reducible]
def package {s t : Ty} (i : Image s t) : Engine where
  read ns := (ns.foldl (Pulls.resume (sticky i.step)) ([],some i.beginAt)).1
  checkpoint := (JointPull.inspect i).state
  instructions := (JointPull.inspect i).cost

@[instance_reducible]
def rich := package (Pull.generate (baseline none).base)
@[instance_reducible]
def compact := package (Pull.generate (baseline none).selected)

end InstalledPull

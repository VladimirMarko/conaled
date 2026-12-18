import Engines

set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
open StreamBlocks StreamBlocks.Pull

def expected (ns : List Nat) :=
  let k := (baseline none).base
  (ns.foldl (Pulls.resume (sticky k.tick)) ([],some k.beginAt)).1

def Correct (e : Engine) := ∀ ns, e.read ns = expected ns

theorem rich_correct : Correct rich := fun ns =>
  congrArg Prod.fst (history (baseline none).base ns)

theorem compact_correct : Correct compact := fun ns =>
  congrArg Prod.fst (small_replay (baseline none).base
    (baseline none).left.select.2 (baseline none).right.select.2 ns)

end InstalledPull

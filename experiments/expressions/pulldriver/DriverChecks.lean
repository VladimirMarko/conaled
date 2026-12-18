import DriverProof
import DriverEntry
import IndependentCheck

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull.Driver

private theorem logical_eq (n : Nat) :
    logical n = some (trial n) := fresh _ n

private theorem reduced : (logical 0).isSome = true := rfl

private theorem pending :
    session (lower (generate sample.selected)) [6,0] =
      some ([(2,0)],some (show V (layout two .base) from (((11,8),10),(1,10)))) :=
  (reference _ _).trans (congrArg some middle)

private theorem halt :
    session (lower (generate sample.selected)) [6,0,3,1] = some ([(2,0),(5,1)],none) :=
  (reference _ _).trans (congrArg some end_cut)

private theorem sticky_exit (n : Nat) :
    more (lower (generate sample.selected)) none n = some ([],none) :=
  (resumed _ none n).trans (congrArg some (stopped _ _))

private theorem any_input (a b : Pair) (ns : List Nat) :
    let k := changed a b
    session (lower (generate k.selected)) ns =
      some (Prod.map id (Option.map (projectAt k.base k.left.select.2 k.right.select.2))
        (Pulls.run (sticky k.base.tick) (some k.base.beginAt) ns.sum)) :=
  selected _ ns

private theorem any_direct (a b : Pair) (ns : List Nat) :
    let k := (seeded a b 2 3 none).base
    session (lower (generate k)) ns =
      some (Prod.map id (Option.map save)
        (Pulls.run (sticky k.tick) (some k.beginAt) ns.sum)) :=
  emitted _ ns

private theorem short_fuel :
    exec (lower (generate sample.selected)) 4 .head
      ⟨1,some (generate sample.selected).beginAt,none,[]⟩ = none := rfl

private theorem reread (a : Pair) (ns : List Nat) :
    let o := lower (generate (changed a a).selected)
    session o ns = start o ns.sum :=
  (reference _ ns).trans (fresh _ _).symm

end StreamBlocks.Pull.Driver

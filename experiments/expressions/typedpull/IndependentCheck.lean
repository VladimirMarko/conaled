import Independent
import Measure

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler

theorem every_seed (a b : Nat × Nat) (ns : List Nat) :
    let k := changed a b
    let code := generate k.selected
    ns.foldl (Pulls.resume (sticky code.step)) ([],some code.beginAt) =
      Prod.map id (Option.map (projectAt k.base k.left.select.2 k.right.select.2))
        (ns.foldl (Pulls.resume (sticky k.base.tick)) ([],some k.base.beginAt)) :=
  small_replay _ _ _ ns

def trial (k : Nat) := Pulls.run (sticky (generate sample.selected).step)
  (some (generate sample.selected).beginAt) k

theorem middle : trial 6 = ([(2,0)],some (show V (layout two .base) from
    (((11,8),10),(1,10)))) := by
  have h := every_seed (1,0) (0,1) [6]
  dsimp only at h
  rw [Pulls.history,Pulls.history] at h
  exact h.trans (by rfl)

theorem end_cut : trial 10 = ([(2,0),(5,1)],none) := by
  have h := every_seed (1,0) (0,1) [6,0,3,1]
  dsimp only at h
  rw [Pulls.history,Pulls.history] at h
  exact h.trans (by rfl)

#eval compare "change" sample

end StreamBlocks.Pull

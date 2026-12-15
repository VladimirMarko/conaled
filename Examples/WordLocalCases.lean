import Examples.WordLocal

/-! Two gates suffice to separate instruction validity, request identity
and the observations that a scalar summary can hide. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search

private def old : Source := ⟨0,true,true,false⟩
private def other : Source := {old with last := true}
private def both := Patch.first true false
private def swap := Patch.first false true

private def stale :=
  let a := loadSource bit old [true] [true]
  let b := loadSource bit other [true] [true]
  let z := (a.edit both).1
  let w := (b.edit both).1
  (((b.request old both).isNone,(a.request old both).isSome),
    (z.get 2,w.get 2),(rebind bit z [true] [false]).1.get 2,
    (rebind bit w [true] [false]).1.get 2)

private theorem stale_version :
    old.old both = other.old both ∧ old.root = other.root ∧
    stale = ((true,true),((some true,1),(some true,1)),(some false,1),(some true,1)) := by decide

private def independent (d : Source) :=
  checkOne (graph old.network) (graph d.network) 0

private theorem different_intent :
    independent (other.apply both) = false ∧
    independent (old.apply both) = true ∧ independent (old.apply swap) = true ∧
    (old.apply both).read 0 ≠ (old.apply swap).read 0 := by decide

private def orderTest :=
  let a := loadSource bit (old.apply both) [true] [false]
  let (b,t) := a.edit swap
  let c := (b.edit (.last true)).1
  (t.map Event.changed,(a.get 0,b.get 0),(c.get 2,a.get 2),b.get 2)

private theorem same_measure :
    orderTest = ([false],((some true,2),(some false,2)),((some true,1),(some false,1)),
      (some false,1)) := by decide

local instance : DecidableEq (FreeMonoid Bool) := inferInstanceAs (DecidableEq (List Bool))

private theorem dense :
    let a := loadSource FreeMonoid.of (old.apply both) [true] [false]
    let (b,t) := a.edit swap
    t.map Event.changed = [true,true] ∧ b.info.total.toList = [false,true,false] := by decide

private theorem duplicate :
    let a := loadSource bit old [] []
    let b := (a.edit both).1
    let c := (b.edit (.first false false)).1
    PositiveTrie.get b.users 0 = [0,0] ∧ PositiveTrie.get c.users 0 = [] ∧
      PositiveTrie.get c.users 1 = [0,1] ∧ c.get 0 = (none,0) := by decide

private theorem compiled_branches (xs ys : List Action) (i : Nat) :
    let s := loadSource bit old [true] [false]
    let z := (s.edit both).1
    checkOne s.view.net z.view.net 0 ∧
    (xs.foldl (step bit) s).get i =
      (let a := xs.foldl follow (old,[true],[false])
       ((bind a.1.code a.2.1 a.2.2).fresh bit).get i) ∧
    (ys.foldl (step bit) z).get i =
      (let a := ys.foldl follow (old.apply both,[true],[false])
       ((bind a.1.code a.2.1 a.2.2).fresh bit).get i) :=
  ⟨old.checked both,(answers bit old [true] [false] xs i).2.2,
    (answers bit old [true] [false] (.patch old both :: ys) i).2.2⟩

end StackMachine.Wiring.Incremental.Chain

import Examples.WordSparse
import Examples.WordRefreshCases

namespace StackMachine.Wiring.Incremental
open Applications.Parallel.PrefixDAG Sparse Slots SquareKit.Author Rebinding

example {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M) (c : BinaryCode)
    (x y u v : List Bool) (pre : Bool) (i : Nat) :
    let s := (change μ (Incremental.start μ pre (bind c x y)) u v).1
    let word := binaryValue (List Bool) List.append c u v
    s.info = measureOf μ word ∧ (s.get i).1 = word[i]? := by
  have h := ((initial μ pre (bind c x y)).change u v).1
  have ok := prepared μ u v c [] ()
  exact ⟨h.info_eq.trans ok.info_eq,
    (congrArg Prod.fst (h.get_eq i)).trans (ok.get_eq i).1⟩

example (pre : Bool) (b : Binding Bool) (es : List (Edit Bool)) (i : Nat) :
    let s := es.foldl (Incremental.advance bit pre) (Incremental.start bit pre b)
    let v := (es.foldl Binding.next b).fresh bit
    s.info = v.info ∧ s.get i = v.get i := by
  have h := (initial bit pre b).history pre es
  exact ⟨h.info_eq,h.get_eq i⟩

def swapped (pre : Bool) (c : BinaryCode) :=
  change bit (Incremental.start bit pre (bind c [true] [false])) [false] [true]

-- The two letters move. The aggregate at their first join stays fixed.
example : (swapped false share).2.1.map Event.gate = [0] ∧
    (swapped true share).2.1.map Event.gate = [0,1] ∧
    (swapped false repeatBoth).2.1.map Event.gate = [0,1] ∧
    (swapped true repeatBoth).2.1.map Event.gate = [0,1,2] ∧
    ((swapped false share).1.get 0).1 = some false :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

private def old := Incremental.start bit false (bind share [true] [false])
private def edit := change bit old [true] [true]

-- Both arcs point to gate one. Process it once. Old reads remain valid.
example : edit.2.1.map Event.gate = [0,1] ∧
    (old.get 1).1 = some false ∧ (edit.1.get 1).1 = some true ∧
    (change bit edit.1 [true] [true]).2.1.length = 0 :=
  ⟨by decide,by decide,by decide,by decide⟩

local instance : DecidableEq (FreeMonoid Bool) := inferInstanceAs (DecidableEq (List Bool))

example :
    let s := Incremental.start FreeMonoid.of false (bind share [true] [false])
    let u := change FreeMonoid.of s [false] [true]
    u.2.1.map Event.gate = [0,1] ∧
      u.1.info.total.toList = [false,true,false,true] := by decide

def twiceLeft : BinaryCode := pairCall (firstArg binarySig) (firstArg binarySig)

private def stale (pre : Bool) :=
  let u := Incremental.start bit pre (bind twiceLeft [] [])
  let v := Incremental.start bit pre (bind both [] [])
  let z := change bit {v with policy := u.policy} [] [true]
  let good := Incremental.advance bit pre u (.replace (bind both [] []))
  (u.net.size,v.net.size,(z.1.get 0).1,((change bit good [] [true]).1.get 0).1)

example : stale true = (1,1,none,some true) ∧ stale false = (1,1,none,some true) :=
  ⟨by decide,by decide⟩

end StackMachine.Wiring.Incremental

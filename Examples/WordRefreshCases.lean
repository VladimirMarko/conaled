import Examples.WordRefresh

namespace StackMachine.Wiring.Rebinding
open Applications.Parallel.PrefixDAG Slots FirstOrderCompiler SquareKit.Author

def bit (a : Bool) : Weight := Multiplicative.ofAdd (if a then 1 else 0)

def bind (c : BinaryCode) (x y : List Bool) : Binding Bool :=
  let u := build c [] ()
  ⟨u.1,u.2.1,x,y⟩

def mirror : BinaryCode := pairCall (secondArg binarySig) (firstArg binarySig)

def layout (c : BinaryCode) :=
  let u := build c [] ()
  Layout.make u.1 u.2.1

example (c : BinaryCode) (qs : List (Layout.Request Bool)) :
    Layout.answers (layout c) none qs =
      qs.map fun (l,r,i) => (binaryValue (List Bool) List.append c l r)[i]? := by
  rw [layout,Layout.answers_eq (old := none) bit _ _ trivial]
  apply List.map_congr_left
  rintro ⟨l,r,i⟩ _
  exact ((prepared bit l r c [] ()).get_eq i).1

example (c : BinaryCode) (x y : List Bool) (es : List (Edit Bool)) (i : Nat) :
    let b := bind c x y
    (versions bit b (b.fresh bit) es).map (fun v => (v.info,(v.get i).1)) =
      (es.scanl Binding.next b).tail.map fun u =>
        ((u.fresh bit).info,((u.fresh bit).get i).1) := by
  simp only [versions_eq,List.map_map,Function.comp_def]

def original := bind share [false,true] []

def changeOrder {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M) :=
  rebind μ original.plan original.root (original.fresh μ) [true,false] []

-- Both leaf measures agree for the bit count. The whole table survives.
-- Looking up the same position must still return a different letter.
example : (changeOrder bit).2 = (0,0) ∧
    ((original.fresh bit).get 0).1 = some false ∧
    ((changeOrder bit).1.get 0).1 = some true := by decide

local instance : DecidableEq (FreeMonoid Bool) := inferInstanceAs (DecidableEq (List Bool))

example : (changeOrder FreeMonoid.of).2 = (2,2) ∧
    (changeOrder FreeMonoid.of).1.info.total.toList = [true,false,true,false] := by decide

private def first := Layout.lookup [false,true] [] (layout share) none 0

example : first.2.1 = 2 ∧
    Layout.lookup [true,false] [] (layout share) first.2.2 0 =
      (some true,0,first.2.2) ∧
    (Layout.lookup [true,false] [] (layout share) first.2.2 1).1 = some false := by decide

private def splitSlots : List (Layout.Request Bool) :=
  [([true],[true],1),([true],[false],1),([],[true],1),([false],[true],1),
   ([false],[true],2),([false],[true],4)]

example : Layout.answers (layout share) none splitSlots =
    [some true,some false,some true,some true,some false,none] := by decide

private def xy := bind both [false] [true]
private def yx := bind mirror [false] [true]

-- Neither size nor total nor the query triple identifies the plan.
private def stale := (Layout.lookup xy.left xy.right (layout both) none 0).2.2

example : xy.plan.count = yx.plan.count ∧
    (xy.fresh bit).info.total.toAdd = (yx.fresh bit).info.total.toAdd ∧
    (Layout.lookup yx.left yx.right (layout mirror) stale 0).1 = some false ∧
    (Layout.lookup yx.left yx.right (layout mirror) none 0).1 = some true := by decide

example : (versions bit xy (xy.fresh bit) [.replace yx,.change [true] [true],
    .change [true] [false],.change [] [false],.replace xy]).map (fun v => (v.get 0).1) =
      [some true,some true,some false,some false,some false] := by decide

end StackMachine.Wiring.Rebinding

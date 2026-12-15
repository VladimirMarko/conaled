import Examples.WordRewire
import Examples.WordSparseCases

namespace StackMachine.Wiring.Incremental.Rewire
open Applications.Parallel.PrefixDAG Sparse Slots SquareKit.Author Rebinding Search

def compileEdit {M : Type} [Monoid M] [DecidableEq M] (s : Session Bool M)
    (c : BinaryCode) (mode : Strategy) :=
  let (w,r,_) := build c [] ()
  install s w r mode

private theorem compiled_change {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M)
    {s z : Session Bool M} {b : Binding Bool} {c : BinaryCode} {mode : Strategy}
    {trace : List Event} (h : Matches μ s b) (ok : compileEdit s c mode = some (z,trace))
    (x y : Word) (i : Nat) :
    let u := (change μ z x y).1
    let word := binaryValue (List Bool) List.append c x y
    u.info = measureOf μ word ∧ (u.get i).1 = word[i]? := by
  have m := ((h.install (w := (build c [] ()).1) (r := (build c [] ()).2.1) ok).1.change x y).1
  have ref := prepared μ x y c [] ()
  exact ⟨m.info_eq.trans ref.info_eq,(congrArg Prod.fst (m.get_eq i)).trans (ref.get_eq i).1⟩

-- Keep both sessions, then change the bindings independently.
private theorem independent_histories {M : Type} [Monoid M] [DecidableEq M] (μ : Bool → M)
    {s z : Session Bool M} {b : Binding Bool} {w : Plan} {r : Ref} {i : Nat}
    {trace : List Event} (h : Matches μ s b) (ok : install s w r (.single i) = some (z,trace))
    (xs ys : List (Edit Bool)) (j : Nat) :
    Change s.net (graph w.graph) i ∧
    (xs.foldl (advance μ false) s).get j = ((xs.foldl Binding.next b).fresh μ).get j ∧
    (ys.foldl (advance μ false) z).get j =
      ((ys.foldl Binding.next {b with plan := w,root := r}).fresh μ).get j :=
  ⟨((install_single_iff s w r i).mp (by rw [ok]; rfl)).2,
    (h.history false xs).get_eq j,(h.continue_with ok false ys).2 j⟩

def twiceRight : BinaryCode := pairCall (secondArg binarySig) (secondArg binarySig)

def users (p : Policy) (k : Nat) :=
  match p with
  | .dynamic d => PositiveTrie.get d k
  | .static .. => []

private def repeatTest (c : BinaryCode) :=
  let s := Incremental.start bit false (bind twiceLeft [] [])
  (compileEdit s c (.single 0)).map fun (z,es) =>
    (es.map Event.changed,users z.policy 0,users z.policy 1,
      ((change bit z [] [true]).1.get 0).1,((change bit s [] [true]).1.get 0).1)

private theorem repeated_edges : repeatTest both = some ([false],[0],[0],some true,none) ∧
    repeatTest twiceRight = some ([false],[],[0,0],some true,none) :=
  ⟨by decide,by decide⟩

local instance : DecidableEq (FreeMonoid Bool) := inferInstanceAs (DecidableEq (List Bool))

private def swapTest :=
  let s := Incremental.start FreeMonoid.of true (bind both [true] [true])
  (compileEdit s mirror (.single 0)).map fun (z,es) =>
    (es.map Event.changed,(change FreeMonoid.of z [true] [false]).1.info.total.toList,
      (change FreeMonoid.of s [true] [false]).1.info.total.toList)

private theorem equal_inputs : swapTest = some ([false],[false,true],[true,false]) := by decide

private def rootTest :=
  let s := Incremental.start bit true (bind both [true] [])
  (compileEdit s discard .same).map fun (z,es) => (es.length,s.get 0,z.get 0)

private theorem select_root : rootTest = some (0,(some true,1),(some true,0)) := by decide

private theorem earlier_gate {n i : Nat} (lt : i < n) :
    ∃ p, checked n (.inr i) = some p ∧ pin n (.inr i) = p := by
  obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp ((checked_gate n i).mpr lt)
  exact ⟨p,e,checked_pin e⟩

private theorem forward_reference : (decode 1 (.inr 2) (.inl 0)).isNone ∧
    (decode 1 (.inr 1) (.inr 0)).isNone ∧ (decode 1 (.inr 0) (.inl 0)).isSome ∧
    pin 1 (.inr 2) = .one := by decide

private def hidden :=
  let s := Incremental.start bit false (bind both [true] [false])
  (compileEdit s mirror (.single 0)).map fun (z,es) =>
    (es.map Event.changed,s.get 0,z.get 0)

private theorem hidden_swap : hidden = some ([false],(some true,1),(some false,1)) := by decide

private def twoRows (u v : BinaryCode) : BinaryCode := pairCall u v

-- The two subexpressions occupy ranks 0 and 1. Swapping the
-- operands in both preserves all user memberships.
private def unexpected :=
  let s := Incremental.start FreeMonoid.of false (bind repeatBoth [true] [false])
  let c := twoRows mirror mirror
  ((compileEdit s c (.single 0)).isNone,
    (compileEdit s c (.fromRank 0)).map fun (z,_) => z.info.total.toList)

private theorem reject_other_swap : unexpected = (true,some [false,true,false,true]) := by decide

-- The changed gate has a consumer. The order of the output changes
-- at both ranks even though all lengths agree.
private def propagate :=
  let s := Incremental.start FreeMonoid.of false (bind (twoRows both both) [true] [false])
  (compileEdit s (twoRows mirror both) (.single 1)).map fun (z,es) =>
    (es.map Event.gate,es.map Event.changed,z.info.total.toList)

private theorem ordered_propagation : propagate = some ([1,2],[true,true],[false,true,true,false]) := by decide

private theorem empty_network :
    let c := firstArg binarySig
    let b := bind c [true] []
    let s := Incremental.start bit false b
    (install s b.plan (.inr 0) .same).isNone ∧
      (install s b.plan (.inl 1) .same).isSome ∧
      (install s b.plan (.inl 1) (.single 0)).isNone := by decide

end StackMachine.Wiring.Incremental.Rewire

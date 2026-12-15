import Examples.WordNetwork
import Applications.Parallel.PrefixIndex

/-! Bind the two payloads separately from the stack program. Reusing a
plan with new payloads rebuilds all measures in topological order. -/
namespace StackMachine.Wiring
open SquareKit.Author Applications.Parallel.PrefixDAG Sequences.OrderedSummary
variable {A M : Type} [Monoid M]

structure View (A M : Type) where
  n : Nat
  root : Port n
  table : Table M
  chunks : Nat → List A
  cached : Nat → Measure M

def View.info (v : View A M) := read v.cached v.table v.root

def View.get (v : View A M) (i : Nat) : Option A × Nat :=
  if i < v.info.width then seek v.chunks v.cached v.table v.n v.root i else (none,0)

def prepare (μ : A → M) (w : Plan) (root : Ref) (x y : List A) : View A M :=
  let l := measureOf μ x
  let r := measureOf μ y
  let seed := fun j : Nat => if j = 0 then l else r
  ⟨w.count,pin w.count root,index seed w.graph,(fun j => if j = 0 then x else y),seed⟩

def View.Valid (μ : A → M) (v : View A M) (u : List A) :=
  Represents μ v.chunks v.table v.root u ∧
    (∀ j, v.cached j = measureOf μ (v.chunks j)) ∧ v.table.size = v.n

variable (μ : A → M) (x y : List A)

theorem prepared_of_value (w : Plan) (i : Ref) (u : List A)
    (h : value (fun j => if j = 0 then x else y) [] List.append w i = u) :
    View.Valid μ (prepare μ w i x y) u := by
  let xs := fun j : Nat => if j = 0 then x else y
  let seed := fun j : Nat => if j = 0 then measureOf μ x else measureOf μ y
  have hs : ∀ j, seed j = measureOf μ (xs j) := by
    intro j
    simp only [seed,xs]
    split <;> rfl
  refine ⟨?_,hs,size_index seed _⟩
  subst u
  exact indexed μ xs hs w.graph (pin _ i)

theorem prepared (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    View.Valid μ (prepare μ (build c s z).1 (build c s z).2.1 x y)
      (binaryValue (List A) List.append c x y) := by
  exact prepared_of_value μ x y _ _ _ (expansion _ [] List.append c s z).2

variable {μ} {v : View A M} {u : List A}

theorem View.Valid.info_eq (h : v.Valid μ u) : v.info = measureOf μ u :=
  h.1.correct h.2.1

theorem View.Valid.get_eq (h : v.Valid μ u) (i : Nat) :
    (v.get i).1 = u[i]? ∧ (v.get i).2 ≤ v.table.size := by
  unfold get
  rw [h.2.2,h.info_eq]
  split
  · exact h.1.seek_eq h.2.1 i _ le_rfl
  · next ge => exact ⟨(List.getElem?_eq_none (Nat.le_of_not_gt ge)).symm, Nat.zero_le _⟩

end StackMachine.Wiring

namespace StackMachine.Wiring
open FirstOrderCompiler SquareKit.Author Applications.Parallel.PrefixDAG

def pairCall (a b : Term Bin Γ .base) : Term Bin Γ .base :=
  .prim (.call _ declared) (.pair a b)

def both : BinaryCode := pairCall (firstArg binarySig) (secondArg binarySig)

def share : BinaryCode := .letE both (pairCall (.var .here) (.var .here))

def discard : BinaryCode := .letE both (.fst (.var (.there .here)))

def repeatBoth : BinaryCode := pairCall both both

example : (build share [] ()).1.graph =
    Network.push (.push .empty (.input 0) (.input 1)) (.gate 0) (.gate 0) := rfl

example : (build repeatBoth [] ()).1.graph =
    Network.push (.push (.push .empty (.input 0) (.input 1)) (.input 0) (.input 1))
      (.gate 1) (.gate 0) := rfl

example : build discard [] () =
    (⟨1,.push .empty (.input 0) (.input 1)⟩,.inl 0,()) := rfl

example : (build share [.base,.base] (1,0,())).2.2 = (.inl 1,.inl 0,()) :=
  saved share [.base,.base] (1,0,())

end StackMachine.Wiring

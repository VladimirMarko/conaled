import Applications.Stack.Evolving
import Applications.Parallel.PrefixDAG
import Applications.Stack.Realization
import Examples.ScopeLibrary
import SquareKit.FirstOrderPaired

/-! Compile a binary word expression to the ordinary stack instruction
sequence. Executing over port references records one gate per call. -/
namespace StackMachine.Wiring
open FirstOrderCompiler Applications.Parallel.PrefixDAG Evolving

structure Plan where
  count : Nat
  graph : Network count

/-- External slot on the left, allocated gate address on the right. -/
abbrev Ref := Sum Nat Nat

def pin (n : Nat) : Ref → Port n
  | .inl i => .input i
  | .inr i => if h : i < n then .gate ⟨i,h⟩ else .one

theorem gate {i n : Nat} (h : i < n) : pin n (.inr i) = .gate ⟨i,h⟩ := by simp [pin,h]

def start : Plan := ⟨0,.empty⟩

def add (w : Plan) (x y : Ref) : Plan × Ref :=
  (⟨w.count+1, .push w.graph (pin _ x) (pin _ y)⟩, .inr w.count)

variable {A : Type} (inputs : Nat → A) (one : A) (op : A → A → A)

def value (w : Plan) (i : Ref) :=
  (pin w.count i).run inputs one (w.graph.run inputs one op)

def Holds (w : Plan) (i : Ref) (x : A) :=
  (∀ j, i = .inr j → j < w.count) ∧ value inputs one op w i = x

theorem persists {w : Plan} {i : Ref} {x : A} (a b : Ref)
    (h : Holds inputs one op w i x) :
    Holds inputs one op (add w a b).1 i x := by
  refine ⟨fun j e => Nat.lt_succ_of_lt (h.1 j e), Eq.trans ?_ h.2⟩
  cases i with
  | inl => rfl
  | inr j =>
    have hj := h.1 j rfl
    simp only [value, add, gate hj, gate (show j < w.count + 1 from Nat.lt_succ_of_lt hj), Port.run, Network.run]
    exact Fin.lastCases_castSucc (⟨j,hj⟩ : Fin w.count)

theorem result (w : Plan) (a b : Ref) :
    Holds inputs one op (add w a b).1 (add w a b).2
      (op (value inputs one op w a) (value inputs one op w b)) := by
  constructor
  · intro i h
    change Sum.inr w.count = (Sum.inr i : Ref) at h
    cases h
    exact Nat.lt_succ_self _
  · simp only [value, add, gate (show w.count < w.count + 1 from Nat.lt_succ_self _), Port.run, Network.run]
    exact Fin.lastCases_last

end StackMachine.Wiring

namespace StackMachine.Wiring
open FirstOrderCompiler SquareKit.Author Evolving FirstOrderRelations

abbrev Bin := SquareKit.FiniteTheory.Op binarySig

def emit : Action Bin Plan Ref
  | _, _, .call s h, w, x => by
    have e : s = named 0 twoInputs := List.mem_singleton.mp h
    subst s
    exact add w x.1 x.2

theorem grows {a b} (p : Bin a b) (w : Plan) (x : Val Ref a) :
    (emit p w x).1.count = w.count + 1 := by
  cases p with
  | call s h =>
    have e : s = named 0 twoInputs := List.mem_singleton.mp h
    subst s
    rfl

variable {A : Type} (inputs : Nat → A) (one : A) (op : A → A → A)

theorem extends_holds : Extends emit (Holds inputs one op) (binaryMeaning A op) := by
  intro a b p w x y h
  cases p with
  | call s m =>
    have e : s = named 0 twoInputs := List.mem_singleton.mp m
    subst s
    exact ⟨fun _ _ => persists _ _ _ x.1 x.2,
      (show Holds inputs one op (add w x.1 x.2).1 (add w x.1 x.2).2 (op y.1 y.2) from by
        rw [← h.1.2, ← h.2.2]
        exact result _ _ _ _ _ _)⟩

def mapStack (f : Nat → A) : (s : List Ty) → Stack Nat s → Stack A s
  | [], _ => ()
  | a :: s, z => (mapVal f a z.1,mapStack f s z.2)

variable (r : Plan → Ref → A → Prop)

theorem init_val (ok : ∀ i, r start (.inl i) (inputs i)) (a : Ty) (x : Val Nat a) :
    Related (atWorld r start) a (mapVal Sum.inl a x) (mapVal inputs a x) := by
  induction a with
  | base => exact ok x
  | unit => trivial
  | prod a b ih jh => exact ⟨ih _,jh _⟩

theorem init_stack (ok : ∀ i, r start (.inl i) (inputs i)) (s : List Ty) (x : Stack Nat s) :
    Flow.Tails (atWorld r start) s (mapStack Sum.inl s x) (mapStack inputs s x) := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨init_val inputs r ok a _,ih _⟩

def build (c : BinaryCode) (s : Tail) (z : Stack Nat s) :=
  execute emit (compileCode c s) start (((),.inl 0,.inl 1),mapStack Sum.inl s z)

theorem size (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    (build c s z).1.count = Traversal.calls (compileCode c s) := by
  unfold build
  rw [charge emit Plan.count grows]
  exact Nat.zero_add _

theorem compare (law : Extends emit r (binaryMeaning A op))
    (ok : ∀ i, r start (.inl i) (inputs i)) (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    r (build c s z).1 (build c s z).2.1 (binaryValue A op c (inputs 0) (inputs 1)) ∧
    Flow.Tails (atWorld r (build c s z).1) s (build c s z).2.2 (mapStack inputs s z) := by
  have proof := simulates emit r (binaryMeaning A op) law (compileCode c s) start
    (x := (((), .inl 0, .inl 1), mapStack Sum.inl s z))
    (y := (((), inputs 0, inputs 1), mapStack inputs s z))
    ⟨⟨trivial,ok 0,ok 1⟩,init_stack inputs r ok s z⟩
  erw [compileCode_correct (binaryMeaning A op) c s ((), inputs 0, inputs 1) (mapStack inputs s z)] at proof
  exact proof

theorem expansion (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    Holds inputs one op (build c s z).1 (build c s z).2.1 (binaryValue A op c (inputs 0) (inputs 1)) :=
  (compare inputs op _ (extends_holds inputs one op) (fun i => ⟨by simp,rfl⟩) c s z).1

/-- A returned external tag determines the exact reference, even
when distinct inputs carry the same word. -/
def Tags (_ : Plan) (i : Ref) (x : Option Nat) := ∀ j, x = some j → i = .inl j

theorem tags : Extends emit Tags (binaryMeaning (Option Nat) (fun _ _ => none)) := by
  intro a b p w x y _
  cases p with
  | call s m =>
    have e : s = named 0 twoInputs := List.mem_singleton.mp m
    subst s
    exact ⟨fun _ _ h => h,fun j e => nomatch e⟩

theorem tagged (w : Plan) (a : Ty) (x : Val Nat a) {i : Val Ref a}
    (h : Related (atWorld Tags w) a i (mapVal some a x)) : i = mapVal Sum.inl a x := by
  induction a with
  | unit => rfl
  | base => exact h x rfl
  | prod a b ih jh => exact Prod.ext (ih _ h.1) (jh _ h.2)

theorem saved (c : BinaryCode) (s : Tail) (z : Stack Nat s) :
    (build c s z).2.2 = mapStack Sum.inl s z := by
  have aux (w : Plan) (t : List Ty) (x : Stack Nat t) (i : Stack Ref t)
      (h : Flow.Tails (atWorld Tags w) t i (mapStack some t x)) :
      i = mapStack Sum.inl t x := by
    induction t with
    | nil => rfl
    | cons a t ih => exact Prod.ext (tagged w a _ h.1) (ih _ _ h.2)
  exact aux _ _ z _ (compare some _ _ tags (fun _ _ e => congrArg Sum.inl (Option.some.inj e)) c s z).2
end StackMachine.Wiring

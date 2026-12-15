import Applications.Parallel.PrefixRefresh
import Applications.Parallel.PrefixSlots
import Examples.WordLookup

/-! Changing inputs under a fixed compiled plan. An explicit replacement
starts with a new table even if the number of rows stays the same. -/
namespace StackMachine.Wiring
open Applications.Parallel.PrefixDAG Slots

variable {A M : Type} [Monoid M] [DecidableEq M] (μ : A → M)

/-- Return a new view, number of scanned gates and number recombined. -/
def rebind (w : Plan) (root : Ref) (v : View A M) (x y : List A) :=
  let a := measureOf μ x
  let b := measureOf μ y
  let seed := seeds a b
  let make := fun t => (⟨w.count,pin w.count root,t,seeds x y,seed⟩ : View A M)
  if Same (v.cached 0) a ∧ Same (v.cached 1) b then (make v.table,0,0)
  else
    let u := refresh v.cached seed v.table w.graph
    (make u.1,w.count,u.2)

theorem rebind_eq (w : Plan) (root : Ref) (l r x y : List A) :
    let t := rebind μ w root (prepare μ w root l r) x y
    t.1 = prepare μ w root x y ∧ t.2.2 ≤ t.2.1 := by
  simp only [rebind,prepare,ite_true,ite_false,Nat.one_ne_zero]
  split
  · next h =>
    rw [h.1.eq,h.2.eq]
    exact ⟨rfl,le_rfl⟩
  · have eq := refresh_eq (seeds (measureOf μ l) (measureOf μ r))
      (seeds (measureOf μ x) (measureOf μ y)) w.graph (old := index
      (seeds (measureOf μ l) (measureOf μ r)) w.graph) (fun _ _ => rfl)
    exact ⟨congrArg (fun t => (⟨_,pin w.count root,t,seeds x y,
      seeds (measureOf μ x) (measureOf μ y)⟩ : View A M)) eq.1,eq.2⟩

structure Binding (A : Type) where
  plan : Plan
  root : Ref
  left : List A
  right : List A

inductive Edit (A : Type) where
  | change (x y : List A)
  | replace (b : Binding A)

def Binding.fresh (b : Binding A) := prepare μ b.plan b.root b.left b.right

def Binding.next (b : Binding A) : Edit A → Binding A
  | .change x y => {b with left := x, right := y}
  | .replace u => u

def advance (b : Binding A) (v : View A M) : Edit A → View A M
  | .change x y => (rebind μ b.plan b.root v x y).1
  | .replace u => u.fresh μ

def versions (b : Binding A) (v : View A M) : List (Edit A) → List (View A M)
  | [] => []
  | e :: es =>
    let next := advance μ b v e
    next :: versions (b.next e) next es

theorem versions_eq (b : Binding A) (es : List (Edit A)) :
    versions μ b (b.fresh μ) es =
      (es.scanl Binding.next b).tail.map (Binding.fresh μ) := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    have h : advance μ b (b.fresh μ) e = (b.next e).fresh μ := by
      cases e with
      | replace => rfl
      | change => exact (rebind_eq μ _ _ _ _ _ _).1
    rw [versions,h,ih]
    cases es <;> simp

structure Layout where
  n : Nat
  root : Port n
  table : Table Weight

namespace Layout

def make (w : Plan) (root : Ref) : Layout :=
  ⟨w.count,pin w.count root,index unit w.graph⟩

def info (v : Layout) (a b : Pair) := applyTo a b (read unit v.table v.root)

variable {A : Type} (μ : A → Weight) (w : Plan) (root : Ref) (x y : List A)

theorem info_eq : info (make w root) (measureOf μ x) (measureOf μ y) =
    (prepare μ w root x y).info := by
  have eq := read_map (measureOf μ x) (measureOf μ y) (index unit w.graph) (pin w.count root)
  rw [index_map] at eq
  exact eq.symm

structure Query where
  left : Nat
  right : Nat
  pos : Nat
  deriving DecidableEq

def route (v : Layout) (q : Query) : Address × Nat :=
  if q.pos < scale q.left q.right (read unit v.table v.root) then
    locate q.left q.right v.table v.n v.root q.pos
  else (none,0)

def ask (i : Nat) : Query := ⟨x.length,y.length,i⟩

theorem route_eq (i : Nat) :
    let u := route (make w root) (ask x y i)
    (fetch (seeds x y) u.1,u.2) = (prepare μ w root x y).get i := by
  have eq := locate_eq (measureOf μ x) (measureOf μ y) (seeds x y)
    (index unit w.graph) w.count (pin w.count root) i
  rw [index_map] at eq
  simp only [View.get,← info_eq,route,ask,info,applyTo,measureOf]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false]
  · exact eq
  · rfl

abbrev Memo := Option (Query × Address)

def Valid (v : Layout) : Memo → Prop
  | none => True
  | some (q,a) => a = (route v q).1

def reuse (v : Layout) (old : Memo) (q : Query) :=
  match old with
  | none => route v q
  | some (k,a) => if k = q then (a,0) else route v q

def lookup (v : Layout) (old : Memo) (i : Nat) : Option A × Nat × Memo :=
  let q := ask x y i
  let u := reuse v old q
  (fetch (seeds x y) u.1,u.2,some (q,u.1))

theorem lookup_eq {old : Memo} (h : Valid (make w root) old) (i : Nat) :
    let u := lookup x y (make w root) old i
    u.1 = ((prepare μ w root x y).get i).1 ∧
    u.2.1 ≤ ((prepare μ w root x y).get i).2 ∧ Valid (make w root) u.2.2 := by
  rw [← route_eq]
  cases old with
  | none => exact ⟨rfl,le_rfl,rfl⟩
  | some p =>
    obtain ⟨q,a⟩ := p
    change a = _ at h
    subst a
    simp only [lookup,reuse]
    split
    · next e =>
      subst q
      exact ⟨rfl,Nat.zero_le _,rfl⟩
    · exact ⟨rfl,le_rfl,rfl⟩

abbrev Request (A : Type) := List A × List A × Nat

def answers (v : Layout) (old : Memo) : List (Request A) → List (Option A)
  | [] => []
  | (l,r,i) :: qs =>
    let u := lookup l r v old i
    u.1 :: answers v u.2.2 qs

theorem answers_eq {old : Memo} (h : Valid (make w root) old) (qs : List (Request A)) :
    answers (make w root) old qs =
      qs.map fun (l,r,i) => ((prepare μ w root l r).get i).1 := by
  induction qs generalizing old with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨l,r,i⟩ := q
    have eq := lookup_eq μ w root l r h i
    exact congrArg₂ List.cons eq.1 (ih eq.2.2)

end Layout
end StackMachine.Wiring

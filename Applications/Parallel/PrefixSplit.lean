import Applications.Parallel.PrefixPending
import Std.Data.TreeMap

/-! Keep the initial list and a separate ordered map of later arrivals.
An entry present in both is removed only once, from both collections. -/

namespace Applications.Parallel.PrefixDAG.Sparse
namespace Split
abbrev Tree := Std.TreeMap Nat Unit

structure Queue where
  front : List Nat
  later : Tree

def Has (q : Queue) (i : Nat) := i ∈ q.front ∨ i ∈ q.later

structure Matches (q : Queue) (xs : List Nat) : Prop where
  front : Sorted q.front
  view : Sorted xs
  mem : ∀ i, Has q i ↔ i ∈ xs

def add (x : Nat) (q : Queue) :=
  if q.front.head? = some x then q else {q with later := q.later.insert x ()}

theorem added {q : Queue} {xs : List Nat} (h : Matches q xs) (x : Nat) :
    Matches (add x q) (enqueue x xs).1 := by
  refine ⟨by unfold add; split <;> exact h.front, h.view.enqueue x, ?_⟩
  intro i
  rw [mem_enqueue,← h.mem]
  unfold add
  split
  next a =>
    have b := List.mem_of_mem_head? (show x ∈ q.front.head? from a)
    unfold Has
    grind
  next => simp [Has,Std.TreeMap.mem_insert]; grind

def popUsing (q : Queue) (low : Option Nat) : Option (Nat × Queue) :=
  match q.front,low with
  | [],none => none
  | i::is,none => some (i,⟨is,q.later⟩)
  | [],some j => some (j,⟨[],q.later.erase j⟩)
  | i::is,some j =>
    match compare i j with
    | .lt => some (i,⟨is,q.later⟩)
    | .eq => some (j,⟨is,q.later.erase j⟩)
    | .gt => some (j,⟨q.front,q.later.erase j⟩)

def pop (q : Queue) := popUsing q q.later.minKey?

def Removed (q : Queue) (x : Nat) (u : Queue) : Prop :=
  Sorted u.front ∧ Has q x ∧ (∀ i, Has q i → x ≤ i) ∧
    ∀ i, Has u i ↔ i ≠ x ∧ Has q i

theorem least {t : Tree} {j : Nat} (h : t.minKey? = some j) :
    j ∈ t ∧ ∀ i ∈ t, j ≤ i := by
  obtain ⟨m,f⟩ := Std.TreeMap.minKey?_eq_some_iff_mem_and_forall.mp h
  exact ⟨m, fun i g => by apply compare_le_iff_le.mp; intro e; simpa [e] using f i g⟩

theorem removes (q : Queue) (h : Sorted q.front) :
    match pop q with
    | none => ∀ i, ¬ Has q i
    | some (x,u) => Removed q x u := by
  rcases q with ⟨l,t⟩
  simp only [pop,popUsing] at *
  cases a : t.minKey? with
  | none =>
    have h0 := Std.TreeMap.isEmpty_iff_forall_not_mem.mp
      (Std.TreeMap.minKey?_eq_none_iff.mp a)
    cases l <;> simp [Removed,Has,Sorted,h0] at *; grind
  | some j =>
    obtain ⟨m,b⟩ := least a
    cases l with
    | nil => simp [Removed,Has,Sorted,Std.TreeMap.mem_erase]; grind
    | cons x xs =>
      cases c : compare x j <;> simp only [c] <;>
        simp [Removed,Has,Sorted,Std.TreeMap.mem_erase,
          compare_lt_iff_lt,compare_gt_iff_gt] at c h ⊢ <;> grind

theorem popped {q : Queue} {xs : List Nat} (h : Matches q xs) :
    match pop q with
    | none => xs = []
    | some (x,u) => ∃ ys, xs = x::ys ∧ Matches u ys := by
  have spec := removes q h.front
  cases e : pop q with
  | none =>
    rw [e] at spec
    exact List.eq_nil_iff_forall_not_mem.mpr fun i m => spec i ((h.mem i).mpr m)
  | some pair =>
    obtain ⟨x,u⟩ := pair
    rw [e] at spec
    obtain ⟨sorted,mem,le,tail⟩ := spec
    have present := (h.mem x).mp mem
    cases xs with
    | nil => contradiction
    | cons j ys =>
      obtain ⟨lower,rest⟩ := List.pairwise_cons.mp h.view
      have := le j ((h.mem j).mpr List.mem_cons_self)
      have eq : x = j := by grind
      subst j
      refine ⟨ys,rfl,sorted,rest,fun i => ?_⟩
      rw [tail,h.mem]
      grind

def pushAll (q : Queue) (xs : List Nat) := xs.foldl (fun u x => add x u) q

theorem pushed {q : Queue} {xs : List Nat} (h : Matches q xs) (ys : List Nat) :
    Matches (pushAll q ys) (notify xs ys).1 := by
  induction ys generalizing q xs with
  | nil => exact h
  | cons y ys ih => exact ih (added h y)

def beginWith (xs : List Nat) : Queue := ⟨xs,∅⟩
variable {M : Type} [Monoid M] [DecidableEq M]
variable (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Reader.Read)

abbrev run := FrontierRun.run pop pushAll read seed f

theorem transfer (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    let a := Reader.run read seed f fuel t xs
    run read seed f fuel t (beginWith xs) = (a.1,Reader.visits a.2) :=
  FrontierRun.agrees pop pushAll read seed f Matches (by
    intro q xs ok
    have a := popped ok
    cases hq : pop q <;> rw [hq] at a <;> exact a) (@pushed) fuel t
    ⟨h,h,fun _ => by simp [Has,beginWith]⟩

theorem ordered {g : Graph} (hg : Ranked g) (matchUsers : MatchesUsers f (directory g))
    (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    Sorted ((run read seed f fuel t (beginWith xs)).2.map Prod.fst) := by
  rw [transfer read seed f fuel t h, ← Pending.transfer read seed f fuel t h]
  exact Pending.ordered _ _ _ hg matchUsers _ _ h

end Split
end Applications.Parallel.PrefixDAG.Sparse

import Applications.Parallel.PrefixSchedule

/-! Enumerate only a live bucket. Membership determines the resulting
sorted queue, while enumeration order and multiplicity can affect the charge. -/
namespace Applications.Parallel.PrefixDAG.Sparse

private theorem notify_below (j : Nat) (q xs : List Nat) (h : (j :: xs).Pairwise (· > ·)) :
    (notify (j :: q) xs).2 = xs.length := by
  induction xs generalizing j q with
  | nil => rfl
  | cons x xs ih =>
    have lt : x < j := (List.pairwise_cons.mp h).1 x (by simp)
    rw [notify,enqueue,ite_eq_left lt]
    simp only [ih x (j::q) (List.pairwise_cons.mp h).2,List.length_cons]
    omega

theorem notify_descending (xs : List Nat) (h : xs.Pairwise (· > ·)) :
    (notify [] xs).2 = xs.length - 1 := by
  cases xs with
  | nil => rfl
  | cons j xs =>
    rw [notify,enqueue]
    simp [notify_below j [] xs h]

theorem notify_eq {q xs ys : List Nat} (h : Sorted q) (e : ∀ k, k ∈ xs ↔ k ∈ ys) :
    (notify q xs).1 = (notify q ys).1 := by
  apply List.Pairwise.eq_of_mem_iff (h.notify xs) (h.notify ys)
  intro k
  rw [mem_notify, mem_notify,e]

open Search
abbrev MatchesUsers (f : Nat → List Nat) (d : Users) :=
  ∀ k i, i ∈ f k ↔ i ∈ PositiveTrie.get d k

namespace Reader
open Slots
abbrev Read := Nat → List Nat

def start (f : Read) (x y : Bool) :=
  notify [] ((if x then f 0 else []) ++ (if y then f 1 else []))

theorem start_eq {f : Read} {d : Users} (h : MatchesUsers f d) (x y : Bool) :
    (start f x y).1 = (pending d x y).1 := by
  apply notify_eq (by exact List.Pairwise.nil)
  intro k
  cases x <;> cases y <;> simp [h]

theorem sorted (f : Read) (x y : Bool) : Sorted (start f x y).1 :=
  Sorted.notify (show Sorted [] from List.Pairwise.nil) _

def signal (f : Read) (i : Nat) (q : List Nat) (active : Bool) :=
  if active then notify q (f (i+2)) else (q,0)

theorem signal_eq {f : Read} {d : Users} (h : MatchesUsers f d) {q : List Nat} (s : Sorted q)
    (i : Nat) (b : Bool) :
    (signal f i q b).1 = (wake d i q b).1 ∧ Sorted (signal f i q b).1 := by
  cases b with
  | false => exact ⟨rfl,s⟩
  | true => exact ⟨notify_eq s (h _),s.notify _⟩

variable {M : Type} [Monoid M] [DecidableEq M]

def run (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Read) :
    Nat → Store M → List Nat → Store M × List Event
  | 0, t, _ | _, t, [] => (t,[])
  | fuel+1, t, i :: q =>
    let u := updateAt read seed t i
    let z := signal f i q u.2
    let r := run read seed f fuel u.1 z.1
    (r.1,⟨i,u.2,z.2⟩ :: r.2)

def visits (es : List Event) := es.map fun e => (e.gate,e.changed)

theorem run_eq (read : Nat → Option Gate) (seed : Nat → Measure M) {f : Read} {d : Users}
    (h : MatchesUsers f d) (fuel : Nat) (t : Store M) (q : List Nat) (s : Sorted q) :
    let a := run read seed f fuel t q
    let b := runAt read seed d false fuel t q
    a.1 = b.1 ∧ visits a.2 = visits b.2 := by
  induction fuel generalizing t q with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases q with
    | nil => exact ⟨rfl,rfl⟩
    | cons i q =>
      let u := updateAt read seed t i
      have z := signal_eq h (show Sorted q from (List.pairwise_cons.mp s).2) i u.2
      have e := ih u.1 _ z.2
      dsimp only [visits,u] at e z
      simp only [run,runAt,Bool.false_or,visits,List.map_cons,← z.1,e.1,e.2,true_and]
end Reader
end Applications.Parallel.PrefixDAG.Sparse

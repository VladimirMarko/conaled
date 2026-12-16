import Examples.UnarySparse
import Examples.UnaryDepth

/-! Source charges under a left-to-right list tariff. -/
namespace SquareKit.FiniteGeneration.Frontier
set_option autoImplicit false
set_option warningAsError true

variable {X I : Type} [DecidableEq X]

def comparisons (x : X) : List X → Nat
  | [] => 0
  | y :: ys => if x = y then 1 else comparisons x ys + 1

/-- Count row comparisons including earlier admissions at this depth,
which the filter pushes on the front of its local membership list. -/
def membership (xs : List X) : List (Row I X) → Nat
  | [] => 0
  | r :: rs => comparisons r.1 xs + membership (if r.1 ∈ xs then xs else r.1 :: xs) rs

structure Counts where
  reached : Nat
  checked : Nat
  transitions : Nat
  equalities : Nat
  paths : Nat
  deriving Repr, DecidableEq, Inhabited

def profile (os : List I) (step : I → X → X) (ok : X → Bool) :
    Nat → List X → List (Row I X) → Counts
  | 0, _, _ => default
  | _+1, _, [] => default
  | n+1, xs, r :: rs =>
    let level := r :: rs
    let words := (level.map fun t => t.2.length).sum
    let failure := fun t : Row I X => !ok t.1
    if (level.find? failure).isSome then
      ⟨level.length,level.findIdx failure + 1,0,0,words⟩
    else
      let ys := xs ++ keys level
      let candidates := grow os step level
      let later := profile os step ok n ys (fresh ys candidates)
      ⟨level.length + later.reached,level.length + later.checked,
        candidates.length + later.transitions,membership ys candidates + later.equalities,
        words + later.paths⟩

end SquareKit.FiniteGeneration.Frontier

namespace UnaryBody.Sparse
set_option autoImplicit false
set_option warningAsError true
open SquareKit.FiniteGeneration

def alphabet : Enumeration (Option Unit) :=
  ⟨[none,some (),some ()], by intro i; cases i <;> simp⟩

def rot (n : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨(i.val+1) % (n+1),Nat.mod_lt _ (by omega)⟩

def orbit (n : Nat) : Model Unit (Fin (n+1)) := ⟨fun _ => rot n, fun f => f 0⟩

def parity {n : Nat} (x : Fin (n+1)) (y : Fin 2) : Prop := x.val % 2 = y.val

instance {n : Nat} : DecidableRel (@parity n) :=
  fun x y => inferInstanceAs (Decidable (x.val % 2 = y.val))

theorem even (n : Nat) (h : 2 ∣ n+1) :
    Transfers parity (orbit n) (orbit 1) := by
  have action (w : List (Option Unit)) (x : Fin (n+1)) (y : Fin 2) (r : parity x y) :
      parity ((orbit n).run w x) ((orbit 1).run w y) := by
    induction w with
    | nil => exact r
    | cons i w ih =>
      cases i
      · exact ih
      · change (((orbit n).run w x).val + 1) % (n+1) % 2 = (((orbit 1).run w y).val + 1) % 2
        rw [Nat.mod_mod_of_dvd _ h]
        unfold parity at ih
        omega
  exact (transfers_iff _ _ _).mpr fun w => ⟨action w, action w 0 0 rfl⟩

private theorem even_certificate (n : Nat) (h : 2 ∣ n+1) :
    ∃ xs, search parity (orbit n) (orbit 1) alphabet = .inl xs ∧
      certifies parity (orbit n) (orbit 1) xs = true := by
  cases e : search parity (orbit n) (orbit 1) alphabet with
  | inl xs => exact ⟨xs, rfl, accepted e⟩
  | inr w => exact ((minimum e).1 ((transfers_iff _ _ _).mp (even n h) w)).elim

def size (n : Nat) : Option (Nat × Bool) :=
  match search parity (orbit n) (orbit 1) alphabet with
  | .inl xs => some (xs.length,certifies parity (orbit n) (orbit 1) xs)
  | .inr _ => none

#eval [1,2,3,7,15,31,63].map size

open SquareKit.FiniteGeneration.Frontier VariantCheck

variable {I A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def costs (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)
    (os : Enumeration (Option I)) :=
  profile os.values (advance a b) (test R a b) (capacity (Fintype.card A) (Fintype.card B))
    [] [((id,id),[])]

def trial [Fintype I] (a : Model I (Fin 4)) (b : Model I (Fin 2))
    (os : Enumeration (Option I)) :=
  let R := fun x y => report x = y
  let result : (Nat × Bool) ⊕ (List (Option I) × Option (List (Option I)) × Fin 2 × Fin 2) := match h : search R a b os with
    | .inl xs => .inl (xs.length,certifies R a b xs)
    | .inr _ => .inr (observeFailure a b (failure (numbers 4) (numbers 2) h))
  (result, costs R a b os)

#eval [id,swap,alter,cycle].map fun f => trial (one f inspectBoth) coarse letters
#eval trial detail coarse letters
#eval trial (one (fun x => if x = 2 then 3 else x) inspectBoth) coarse letters
#eval [4,16,64].map fun n => costs parity (orbit (n-1)) (orbit 1) alphabet

#eval trial (one swap trip) coarse letters
#eval trial (one Mixed.swap12 trip) coarse letters
#eval trial Mixed.both Mixed.alarmModel Mixed.alphabet

private def conflict : Model Bool (Fin 4) :=
  ⟨fun j => if j then (fun x => if x = 2 then 3 else x) else alter, inspectBoth⟩

private def reverseOrder : Enumeration (Option Bool) :=
  ⟨[some true,some true,some false,none], by decide⟩

private def words (os : Enumeration (Option Bool)) :=
  (search (fun x y => report x = y) conflict Mixed.alarmModel os).getRight?

private theorem first_closed : words Mixed.alphabet = some [some false] := by decide +kernel
private theorem first_open : words reverseOrder = some [some true] := by decide +kernel

#eval trial conflict Mixed.alarmModel Mixed.alphabet
#eval trial conflict Mixed.alarmModel reverseOrder

/-- On a valid invariant all membership requests are made, including identity. -/
def replayCost (a : Model Unit A) (b : Model Unit B) (xs : List (Pair A B)) :=
  comparisons (id,id) xs + (xs.map fun x =>
    comparisons (advance a b none x) xs + comparisons (advance a b (some ()) x) xs).sum

def rotation (n : Nat) :=
  let a := orbit n
  let b := orbit 1
  let cs := costs parity a b letters
  match search parity a b letters with
  | .inr _ => none
  | .inl xs => some (cs.transitions, cs.equalities, replayCost a b xs)

#eval [4,16,64].map fun n => rotation (n-1)

end UnaryBody.Sparse

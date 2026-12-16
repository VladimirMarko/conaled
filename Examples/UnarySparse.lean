import Lean
import SquareKit.FiniteFrontier
import Examples.UnaryCertificate
import Examples.UnaryFailure
import Mathlib.Data.Fintype.BigOperators

namespace UnaryBody.Sparse
open SquareKit.FiniteGeneration
open SquareKit.FiniteGeneration.Frontier
set_option autoImplicit false
set_option warningAsError true

variable {I A B : Type}

def advance (a : Model I A) (b : Model I B) (i : Option I) (x : Pair A B) : Pair A B :=
  step a b i (fun _ => x)

theorem row (a : Model I A) (b : Model I B) (w : List (Option I)) :
    Frontier.read (advance a b) (id,id) w = (a.run w,b.run w) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Frontier.read, ih]; rfl

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)

def test (x : Pair A B) := decide (Valid R a b x.1 x.2)

def capacity (m n : Nat) := m^m * n^n

/-- Breadth-first body search. Pass only the two carrier cardinalities
to the capacity calculation. The left result lists the full orbit and
the right result gives a shortest failing word. -/
def search (os : Enumeration (Option I)) : List (Pair A B) ⊕ List (Option I) :=
  scan os.values (advance a b) (test R a b) (capacity (Fintype.card A) (Fintype.card B))
    [] [((id,id),[])]

theorem correct (os : Enumeration (Option I)) :
    Correct (advance a b) (id,id) (test R a b) (search R a b os) := by
  apply scan_ok _ os.complete _ _ (initial _ _ _)
  simp [Pair, capacity, Fintype.card_prod]

variable {R a b} {os : Enumeration (Option I)}

theorem minimum {w : List (Option I)} (h : search R a b os = .inr w) :
    ¬ Valid R a b (a.run w) (b.run w) ∧
    ∀ v : List (Option I), v.length < w.length → Valid R a b (a.run v) (b.run v) := by
  have e := correct R a b os
  rw [h] at e
  simpa [Correct, Shortest, row, test] using e

theorem invariant [Fintype I] {xs : List (Pair A B)} (h : search R a b os = .inl xs) :
    (∀ x, x ∈ xs ↔ x ∈ table a b) ∧ Transfers R a b := by
  have e := correct R a b os
  rw [h] at e
  change Exact _ _ _ _ at e
  refine ⟨fun x => ?_, (transfers_iff R a b).mpr fun w => ?_⟩
  · simp only [mem_table, e.1, row]
  · exact of_decide_eq_true (e.2 _ ((e.1 _).mpr ⟨w,row _ _ w⟩))

def failure (xs : Enumeration A) (ys : Enumeration B) {w : List (Option I)}
    (h : search R a b os = .inr w) : Failure R a b :=
  witness R a b xs ys w (minimum h).1

theorem agreement [Fintype I] (os : Enumeration (Option I)) :
    (search R a b os).isLeft = check R a b := by
  cases e : search R a b os with
  | inl xs => exact ((check_iff R a b).mpr (invariant e).2).symm
  | inr w =>
    symm
    apply Bool.eq_false_iff.mpr
    exact fun h => (minimum e).1 ((transfers_iff _ _ _).mp ((check_iff _ _ _).mp h) w)

theorem accepted [Fintype I] {xs : List (Pair A B)} (h : search R a b os = .inl xs) :
    certifies R a b xs = true := by
  exact certificate_of_table (invariant h).1 (invariant h).2

end UnaryBody.Sparse

/-! A regression guard for the original implicit enumeration before trying a large orbit.
This only checks these immediate dependencies. -/
open Lean in
run_meta do
  for n in [``UnaryBody.certifies, ``UnaryBody.Sparse.search, ``UnaryBody.Sparse.test,
      ``UnaryBody.witness, ``UnaryBody.Sparse.failure, ``UnaryBody.instDecidableValidOfDecidableRel] do
    let some e := (← getConstInfo n).value? true | throwError "no definition for {n}"
    let names := e.getUsedConstants
    if names.contains ``Pi.instFintype then throwError "function enumeration in {n}"

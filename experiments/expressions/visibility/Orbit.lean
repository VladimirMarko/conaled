import SquareKit.FiniteExplanation
import Mathlib.Data.List.Basic

namespace PolicySearch
open SquareKit SquareKit.FiniteGeneration

variable {I X : Type} (step : X → I → X) (start : X)

def action (i : I) (v : Fin 1 → X) := step (v 0) i

variable [Fintype I] [Fintype X] [DecidableEq X]

def orbit := generate (arity := fun _ => 1) (action step) {start}

theorem reached (w : List I) : w.foldl step start ∈ orbit step start := by
  induction w using List.reverseRecOn with
  | nil => exact subset_generate _ _ (Finset.mem_singleton_self _)
  | append_singleton w i ih =>
    rw [List.foldl_append]
    exact closed (arity := fun _ => 1) (action step) {start} i
      (fun _ => w.foldl step start) (fun _ => ih)

abbrev History (I X : Type) := FinitaryTerm I (fun _ => 1) X

def letters {Y : Type} : History I Y → List I
  | .leaf _ => []
  | .node i v => i :: letters (v 0)

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem replay (t : History I ↥({start} : Finset X)) :
    (letters t).reverse.foldl step start = t.fold (action step) Subtype.val := by
  induction t with
  | leaf x => exact (Finset.mem_singleton.mp x.property).symm
  | node i v ih =>
    rw [letters,List.reverse_cons,List.foldl_append]
    exact congrArg (fun y => step y i) (ih 0)

variable (ok : X → Bool)

def passes := decide (∀ x ∈ orbit step start, ok x = true)

theorem criterion :
    passes step start ok = true ↔ ∀ w : List I, ok (w.foldl step start) = true := by
  rw [passes,decide_eq_true_eq]
  constructor
  · exact fun h w => h _ (reached step start w)
  · intro h x hx
    obtain ⟨t,ht⟩ := (mem_iff (arity := fun _ => 1) (action step) {start} x).mp hx
    rw [← ht,← replay]
    apply h

def separate (is : Enumeration I) (xs : Enumeration X)
    (h : passes step start ok = false) :
    {w : List I // ok (w.foldl step start) = false} := by
  let rows := xs.restrict (orbit step start)
  have bad : ∃ x ∈ rows.values, ok x.val = false := by
    by_contra hn
    have hp : passes step start ok = true := by
      rw [passes,decide_eq_true_eq]
      intro x hx
      cases e : ok x
      · exact False.elim (hn ⟨⟨x,hx⟩,rows.complete _,e⟩)
      · rfl
    simp [hp] at h
  obtain ⟨x,_,hx⟩ := List.chooseX (fun x => ok x.val = false) rows.values bad
  obtain ⟨t,ht⟩ := explain (arity := fun _ => 1) is xs (action step) {start} true x
  exact ⟨(letters t).reverse,by rw [replay,ht]; exact hx⟩

end PolicySearch

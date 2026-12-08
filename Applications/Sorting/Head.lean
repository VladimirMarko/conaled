import Applications.Sorting.DecodedInsertion
import SquareKit.ExecutableRealization

/-!
# Stable descending sorting followed by optional head

The mathematical sort chooses the unique list satisfying the independent
`StableSort` contract on negated integer keys. The implementation is the proved
decoded insertion sort. Records need no equality or ordering instance.

The selected head is a member with maximal key, and the first input record with
that key. Mapping a representation decoder retains these observations, even
when the decoder is not injective.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Sorting.Head

open Squares SquareKit.ExecutableRealization

universe u
variable {α : Type u}

/-- Descending order, permutation of records, and original order at every tie. -/
abbrev DescendingStable (key : α → Int) (xs ys : List α) : Prop :=
  StableSort (fun x => -key x) xs ys

theorem descendingStable_existsUnique (key : α → Int) (xs : List α) :
    ∃! ys, DescendingStable key xs ys :=
  ⟨sortOn (fun x => -key x) xs, sortOn_spec _ _,
    fun _ h => h.unique (sortOn_spec _ _)⟩

/-- Choice of a mathematical solution, rather than an algorithm definition. -/
noncomputable def mathematicalSort (key : α → Int) (xs : List α) : List α :=
  Classical.choose (descendingStable_existsUnique key xs).exists

theorem mathematicalSort_spec (key : α → Int) (xs : List α) :
    DescendingStable key xs (mathematicalSort key xs) :=
  Classical.choose_spec (descendingStable_existsUnique key xs).exists

def insertion (key : α → Int) : List α → List α :=
  DecodedInsertion.sort (fun a b => decide (-key a ≤ -key b))

theorem insertion_spec (key : α → Int) (xs : List α) :
    DescendingStable key xs (insertion key xs) :=
  DecodedInsertion.sort_spec (fun x => -key x) _ (by intros; simp) xs

/-- The independent optional-result contract includes the input-order tie rule. -/
def FirstMaximum (key : α → Int) (xs : List α) : Option α → Prop
  | none => xs = []
  | some a => a ∈ xs ∧ (∀ b ∈ xs, key b ≤ key a) ∧
      (xs.filter (fun b => decide (key b = key a))).head? = some a

theorem DescendingStable.head_spec {key : α → Int} {xs ys : List α}
    (h : DescendingStable key xs ys) : FirstMaximum key xs ys.head? := by
  cases ys with
  | nil =>
    exact (List.Perm.nil_eq h.perm).symm
  | cons a ys =>
    refine ⟨h.perm.mem_iff.mp List.mem_cons_self, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp (h.perm.mem_iff.mpr hb) with he | hm
      · subst b; exact le_rfl
      · have ho := (List.pairwise_cons.mp h.sorted).1 b hm
        change -key a ≤ -key b at ho
        omega
    · have ht := congrArg List.head? (h.stable (-key a))
      simpa using ht.symm

variable {ρ σ : Type}

def listRep (decode : ρ → σ) : Rep :=
  ⟨List ρ, List σ, List.map decode⟩

def optionRep (decode : ρ → σ) : Rep :=
  ⟨Option ρ, Option σ, Option.map decode⟩

/-- All correctness assumptions are discharged by insertion's stable-sort proof. -/
noncomputable def sortingModel (key : σ → Int) (decode : ρ → σ) :
    Square (listRep decode) (listRep decode) where
  impl := insertion (key ∘ decode)
  spec := mathematicalSort key
  commutes xs :=
    ((insertion_spec (key ∘ decode) xs).map decode (fun _ => rfl)).unique
      (mathematicalSort_spec key (xs.map decode))

def sorting (key : σ → Int) (decode : ρ → σ) :
    Top (listRep decode) (listRep decode) where
  model := Erased.mk (sortingModel key decode)
  value := insertion (key ∘ decode)
  correct := by simp only [Erased.out_mk]; rfl

def headModel (decode : ρ → σ) : Square (listRep decode) (optionRep decode) where
  impl := List.head?
  spec := List.head?
  commutes xs := by cases xs <;> rfl

def optionalHead (decode : ρ → σ) : Top (listRep decode) (optionRep decode) :=
  retain (headModel decode)

/-- Compose once using the adopted executable realization operation. -/
def pipeline (key : σ → Int) (decode : ρ → σ) :
    Top (listRep decode) (optionRep decode) :=
  horizontal (optionalHead decode) (sorting key decode)

/-- The runner only projects and applies the selected implementation. -/
def run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Option ρ :=
  (pipeline key decode).value xs

/-- Correctness follows from the retained composed square's commutation law. -/
theorem run_decode (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (run key decode xs).map decode = (mathematicalSort key (xs.map decode)).head? := by
  have h := (pipeline key decode).model.out.commutes xs
  rw [← (pipeline key decode).correct] at h
  simpa only [pipeline, horizontal, sorting, optionalHead, retain, Erased.out_mk,
    sortingModel, headModel, Squares.compose, listRep, optionRep, run] using h

theorem run_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum key (xs.map decode) ((run key decode xs).map decode) := by
  rw [run_decode]
  exact (mathematicalSort_spec key _).head_spec

/-- The selected representation itself retains the first occurrence at a tie. -/
theorem run_representation_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum (key ∘ decode) xs (run key decode xs) :=
  (insertion_spec (key ∘ decode) xs).head_spec

theorem run_eq_none_iff (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    run key decode xs = none ↔ xs = [] := by
  constructor
  · intro h
    have hs := run_representation_spec key decode xs
    rwa [h] at hs
  · rintro rfl
    rfl

theorem run_eq_some_spec (key : σ → Int) (decode : ρ → σ)
    (xs : List ρ) {a : ρ} (h : run key decode xs = some a) :
    a ∈ xs ∧ (∀ b ∈ xs, key (decode b) ≤ key (decode a)) ∧
      (xs.filter (fun b => decide (key (decode b) = key (decode a)))).head? = some a := by
  have hs := run_representation_spec key decode xs
  rwa [h] at hs

end Applications.Sorting.Head

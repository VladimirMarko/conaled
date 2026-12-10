import Applications.Sorting.Head

/-!
# Cached first-maximum selection

`cachedSelect` uses the library's tail-recursive `List.foldl`. Each step computes
the incoming decoded key once and keeps the original record and winning key.
Strict replacement preserves the first record at a tie.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Sorting.Head

universe u
variable {α : Type u}

namespace Cached

/-- One retained record and its key, or no candidate before the first input. -/
abbrev Acc (α : Type u) := Option (α × Int)

/-- Offer a computed key. Equality keeps the earlier record. -/
def offer (acc : Acc α) (x : α) (k : Int) : Acc α :=
  match acc with
  | none => some (x, k)
  | some (a, best) => if best < k then some (x, k) else some (a, best)

/-- Evaluate the incoming key once; the retained key is never recomputed. -/
def step (score : α → Int) (acc : Acc α) (x : α) : Acc α :=
  offer acc x (score x)

@[simp] theorem offer_isSome (acc : Acc α) (x : α) (k : Int) :
    (offer acc x k).isSome = true := by
  cases acc with
  | none => rfl
  | some pair => simp only [offer]; split <;> rfl

def result (acc : Acc α) : Option α := acc.map Prod.fst

/-- Keep the supplied score outside the fold's specialization boundary.
The generated worker is checked separately for per-element closure allocation. -/
@[noinline] def select (score : α → Int) (xs : List α) : Option α :=
  result (xs.foldl (step score) none)

/-- Bounded dispatch avoids scoring when there is no choice to make.
The larger branch uses exactly the existing cached fold. -/
@[noinline] def selectFast (score : α → Int) : List α → Option α
  | [] => none
  | [x] => some x
  | x :: y :: xs => select score (x :: y :: xs)

theorem selectFast_eq_select (score : α → Int) (xs : List α) :
    selectFast score xs = select score xs := by
  cases xs with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

/-- The cache is correct and the retained record is the prefix's first maximum. -/
def Invariant (score : α → Int) (pre : List α) : Acc α → Prop
  | none => pre = []
  | some (a, k) => k = score a ∧ FirstMaximum score pre (some a)

theorem step_invariant (score : α → Int) (pre : List α) (acc : Acc α)
    (x : α) (h : Invariant score pre acc) :
    Invariant score (pre ++ [x]) (step score acc x) := by
  cases acc with
  | none =>
    change pre = [] at h
    subst pre
    simp [step, offer, Invariant, FirstMaximum]
  | some pair =>
    rcases pair with ⟨a, k⟩
    obtain ⟨rfl, ham, hmax, hfirst⟩ := h
    by_cases hx : score a < score x
    · simp only [step, offer, hx, ↓reduceIte, Invariant]
      refine ⟨trivial, by simp, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact le_trans (hmax b hb) (le_of_lt hx)
        · have : b = x := by simpa using hb
          subst b
          exact le_rfl
      · have hf : pre.filter (fun b => decide (score b = score x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          have := hmax b hb
          simp only [decide_eq_true_eq]
          omega
        simp [List.filter_append, hf]
    · simp only [step, offer, hx, ↓reduceIte, Invariant]
      refine ⟨trivial, List.mem_append_left _ ham, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hmax b hb
        · have : b = x := by simpa using hb
          subst b
          omega
      · rw [List.filter_append]
        cases he : pre.filter (fun b => decide (score b = score a)) with
        | nil => simp [he] at hfirst
        | cons b bs => simpa [he] using hfirst

/-- Arbitrary valid initial prefixes are allowed, not just the empty accumulator. -/
theorem foldl_invariant (score : α → Int) (xs pre : List α) (acc : Acc α)
    (h : Invariant score pre acc) :
    Invariant score (pre ++ xs) (xs.foldl (step score) acc) := by
  induction xs generalizing pre acc with
  | nil => simpa using h
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      ih (pre ++ [x]) (step score acc x) (step_invariant score pre acc x h)

theorem invariant_result (score : α → Int) (xs : List α) (acc : Acc α)
    (h : Invariant score xs acc) : FirstMaximum score xs (result acc) := by
  cases acc with
  | none => exact h
  | some pair => exact h.2

end Cached

variable {ρ σ : Type}

/-- The original n-score route. `cachedSelectFast` also skips singleton scoring.
If sorting is already needed, reuse its head instead. -/
def cachedSelect (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Option ρ :=
  Cached.select (key ∘ decode) xs

/-- Exact equality to the original cached fold, including undecoded record fields.
There are no restrictions on either callback or on the input list. -/
theorem cachedSelect_eq_fold (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    cachedSelect key decode xs =
      Cached.result (xs.foldl (Cached.step (key ∘ decode)) none) := rfl

theorem cachedSelect_representation_spec (key : σ → Int) (decode : ρ → σ)
    (xs : List ρ) : FirstMaximum (key ∘ decode) xs (cachedSelect key decode xs) :=
  Cached.invariant_result _ _ _ (Cached.foldl_invariant _ xs [] none rfl)

/-- Equality includes runtime tags that the decoder discards. -/
theorem cachedSelect_eq_select (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    cachedSelect key decode xs = select key decode xs :=
  (cachedSelect_representation_spec key decode xs).unique
    (select_representation_spec key decode xs)

theorem cachedSelect_eq_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    cachedSelect key decode xs = run key decode xs :=
  (cachedSelect_representation_spec key decode xs).unique
    (run_representation_spec key decode xs)

theorem cachedSelect_decode (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (cachedSelect key decode xs).map decode =
      (mathematicalSort key (xs.map decode)).head? := by
  rw [cachedSelect_eq_run, run_decode]

theorem cachedSelect_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum key (xs.map decode) ((cachedSelect key decode xs).map decode) := by
  rw [cachedSelect_eq_run]
  exact run_spec key decode xs

theorem cachedSelect_eq_none_iff (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    cachedSelect key decode xs = none ↔ xs = [] := by
  rw [cachedSelect_eq_run, run_eq_none_iff]

/-- Retain exactly the composed square, changing only its selected executable value. -/
def cachedSelection (key : σ → Int) (decode : ρ → σ) :
    SquareKit.ExecutableRealization.Top (listRep decode) (optionRep decode) where
  model := (pipeline key decode).model
  value := cachedSelect key decode
  correct := (funext (cachedSelect_eq_run key decode)).trans (pipeline key decode).correct

/-- Standalone first maximum with zero score calls on empty and singleton inputs.
Neither callback needs to be injective or surjective. -/
def cachedSelectFast (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Option ρ :=
  Cached.selectFast (key ∘ decode) xs

theorem cachedSelectFast_eq_cachedSelect (key : σ → Int) (decode : ρ → σ)
    (xs : List ρ) : cachedSelectFast key decode xs = cachedSelect key decode xs :=
  Cached.selectFast_eq_select _ _

theorem cachedSelectFast_eq_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    cachedSelectFast key decode xs = run key decode xs :=
  (cachedSelectFast_eq_cachedSelect key decode xs).trans (cachedSelect_eq_run key decode xs)

theorem cachedSelectFast_representation_spec (key : σ → Int) (decode : ρ → σ)
    (xs : List ρ) : FirstMaximum (key ∘ decode) xs (cachedSelectFast key decode xs) := by
  rw [cachedSelectFast_eq_cachedSelect]
  exact cachedSelect_representation_spec key decode xs

theorem cachedSelectFast_decode (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (cachedSelectFast key decode xs).map decode =
      (mathematicalSort key (xs.map decode)).head? := by
  rw [cachedSelectFast_eq_cachedSelect, cachedSelect_decode]

theorem cachedSelectFast_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum key (xs.map decode) ((cachedSelectFast key decode xs).map decode) := by
  rw [cachedSelectFast_eq_cachedSelect]
  exact cachedSelect_spec key decode xs

/-- Recover the same complete pipeline model, including its sorting stage. -/
def cachedSelectionFast (key : σ → Int) (decode : ρ → σ) :
    SquareKit.ExecutableRealization.Top (listRep decode) (optionRep decode) where
  model := (pipeline key decode).model
  value := cachedSelectFast key decode
  correct := (funext (cachedSelectFast_eq_run key decode)).trans (pipeline key decode).correct

end Applications.Sorting.Head

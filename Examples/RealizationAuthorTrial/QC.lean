import Examples.SortingHead

set_option autoImplicit false
set_option warningAsError true

namespace RealizationAuthorTrial.QC

open Squares SquareKit.ExecutableRealization Applications.Sorting.Head

variable {ρ σ : Type}

/-- The selected executable edge retains the complete sorting/head square. -/
def selected (key : σ → Int) (decode : ρ → σ) :
    Top (listRep decode) (optionRep decode) where
  model := Erased.mk (Squares.compose (headModel decode) (sortingModel key decode))
  value := select key decode
  correct := by
    simp only [Erased.out_mk]
    funext xs
    exact select_eq_run key decode xs

theorem selected_recover (key : σ → Int) (decode : ρ → σ) :
    (selected key decode).recover =
      Squares.compose (headModel decode) (sortingModel key decode) := by
  simp only [selected, Realization.recover, Erased.out_mk]

def winner (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Option ρ :=
  (selected key decode).value xs

theorem winner_eq_select (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    winner key decode xs = select key decode xs := rfl

theorem winner_eq_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    winner key decode xs = run key decode xs := by
  have h := congrFun (selected key decode).correct xs
  simpa only [selected, Erased.out_mk, Squares.compose, headModel, sortingModel,
    winner, run, pipeline, horizontal, optionalHead, retain, sorting,
    listRep, optionRep] using h

theorem winner_representation_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum (key ∘ decode) xs (winner key decode xs) := by
  rw [winner_eq_run]
  exact run_representation_spec key decode xs

theorem winner_decode (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (winner key decode xs).map decode =
      (mathematicalSort key (xs.map decode)).head? := by
  have h := (selected key decode).model.out.commutes xs
  rw [← (selected key decode).correct] at h
  simpa only [selected, Erased.out_mk, Squares.compose, headModel, sortingModel,
    listRep, optionRep, winner] using h

theorem winner_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum key (xs.map decode) ((winner key decode xs).map decode) := by
  rw [winner_decode]
  exact (mathematicalSort_spec key _).head_spec

theorem winner_unique (key : σ → Int) (decode : ρ → σ) (xs : List ρ)
    (answer : Option ρ) (h : FirstMaximum (key ∘ decode) xs answer) :
    winner key decode xs = answer :=
  (winner_representation_spec key decode xs).unique h

abbrev Raw := Nat × (Int × String)

def decodeRaw (raw : Raw) : Int × String := (raw.2.1 - 20, raw.2.2)

def rawWinner (xs : List Raw) : Option Raw := winner Prod.fst decodeRaw xs

def sample : List Raw :=
  [(8, (19, "low")), (31, (25, "earlier")), (47, (25, "later")),
    (99, (25, "earlier"))]

theorem sample_winner : rawWinner sample = some (31, (25, "earlier")) := by decide

theorem sample_decoded :
    (rawWinner sample).map decodeRaw = some (5, "earlier") := by decide

theorem sample_contract :
    FirstMaximum (Prod.fst ∘ decodeRaw) sample (some (31, (25, "earlier"))) := by
  rw [← sample_winner]
  exact winner_representation_spec Prod.fst decodeRaw sample

theorem sample_decoded_contract :
    FirstMaximum Prod.fst (sample.map decodeRaw) (some (5, "earlier")) := by
  rw [← sample_decoded]
  exact winner_spec Prod.fst decodeRaw sample

theorem empty_winner : rawWinner [] = none := rfl

theorem singleton_winner (raw : Raw) : rawWinner [raw] = some raw := rfl

theorem distinct_payload_tie :
    rawWinner [(31, (25, "earlier")), (47, (25, "later"))] =
      some (31, (25, "earlier")) := by decide

theorem equal_decoded_distinct_tags :
    decodeRaw (31, (25, "earlier")) = decodeRaw (99, (25, "earlier")) ∧
      rawWinner [(31, (25, "earlier")), (99, (25, "earlier"))] =
        some (31, (25, "earlier")) := by decide

theorem wrong_tie_control :
    let xs : List (Examples.SortingHead.Record String) := [⟨5, "first"⟩, ⟨5, "second"⟩]
    let ys : List (Examples.SortingHead.Record String) := [⟨5, "second"⟩, ⟨5, "first"⟩]
    Applications.Sorting.KeySorted (fun x => -x.key) ys ∧ ys.Perm xs ∧
      ys.head? ≠ Examples.SortingHead.winner xs ∧
      ¬ DescendingStable Examples.SortingHead.Record.key xs ys :=
  Examples.SortingHead.sorted_permutation_does_not_fix_ties

section Reporting

variable {τ : Type}

/-- A weaker executable observation keeps the same complete model. -/
def reported (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ) :
    Realization (fun s : Square (listRep decode) (optionRep decode) =>
      fun xs => (s.impl xs).map observe) where
  model := (selected key decode).model
  value := fun xs => (winner key decode xs).map observe
  correct := by
    funext xs
    exact congrArg (Option.map observe) (congrFun (selected key decode).correct xs)

theorem reported_recover (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ) :
    (reported key decode observe).recover =
      Squares.compose (headModel decode) (sortingModel key decode) := by
  exact selected_recover key decode

theorem reported_exact (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ)
    (xs : List ρ) :
    (reported key decode observe).value xs = (run key decode xs).map observe :=
  congrArg (Option.map observe) (winner_eq_run key decode xs)

theorem reported_contract (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ)
    (xs : List ρ) :
    FirstMaximum (key ∘ decode) xs (winner key decode xs) ∧
      FirstMaximum key (xs.map decode) ((winner key decode xs).map decode) ∧
      (reported key decode observe).value xs = (winner key decode xs).map observe :=
  ⟨winner_representation_spec key decode xs, winner_spec key decode xs, rfl⟩

def rawReport (xs : List Raw) : Option (Nat × String) :=
  (reported Prod.fst decodeRaw (fun raw => (raw.1, raw.2.2))).value xs

theorem rawReport_exact (xs : List Raw) :
    rawReport xs = (rawWinner xs).map (fun raw => (raw.1, raw.2.2)) := rfl

theorem rawReport_of_winner (xs : List Raw) (raw : Raw)
    (h : rawWinner xs = some raw) :
    rawReport xs = some (raw.1, raw.2.2) := by
  rw [rawReport_exact, h]
  rfl

theorem sample_report : rawReport sample = some (31, "earlier") :=
  rawReport_of_winner sample _ sample_winner

theorem empty_report : rawReport [] = none := rfl

theorem singleton_report (raw : Raw) : rawReport [raw] = some (raw.1, raw.2.2) :=
  rawReport_of_winner [raw] raw (singleton_winner raw)

theorem distinct_payload_report :
    rawReport [(31, (25, "earlier")), (47, (25, "later"))] =
      some (31, "earlier") :=
  rawReport_of_winner _ _ distinct_payload_tie

theorem equal_decoded_report :
    rawReport [(31, (25, "earlier")), (99, (25, "earlier"))] =
      some (31, "earlier") :=
  rawReport_of_winner _ _ equal_decoded_distinct_tags.2

end Reporting

end RealizationAuthorTrial.QC

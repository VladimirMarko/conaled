import Applications.Sorting.Head

set_option autoImplicit false
set_option warningAsError true

namespace RealizationAuthorTrial.QB

open Squares Applications.Sorting.Head

variable {ρ σ : Type}

noncomputable def composedModel (key : σ → Int) (decode : ρ → σ) :
    Square (listRep decode) (optionRep decode) :=
  compose (headModel decode) (sortingModel key decode)

def selected (key : σ → Int) (decode : ρ → σ) (xs : List ρ) : Option ρ :=
  select key decode xs

theorem selected_eq_run (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    selected key decode xs = run key decode xs :=
  select_eq_run key decode xs

theorem selected_eq_composed_impl (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    selected key decode xs = (composedModel key decode).impl xs :=
  selected_eq_run key decode xs

noncomputable def selectedModel (key : σ → Int) (decode : ρ → σ) :
    Square (listRep decode) (optionRep decode) where
  impl := selected key decode
  spec := (composedModel key decode).spec
  commutes xs :=
    (congrArg (Option.map decode) (selected_eq_composed_impl key decode xs)).trans
      ((composedModel key decode).commutes xs)

theorem selectedModel_eq_composed (key : σ → Int) (decode : ρ → σ) :
    selectedModel key decode = compose (headModel decode) (sortingModel key decode) :=
  Square.ext (selected_eq_composed_impl key decode) (fun _ => rfl)

theorem selected_representation_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum (key ∘ decode) xs (selected key decode xs) :=
  select_representation_spec key decode xs

theorem selected_decode (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    (selected key decode xs).map decode =
      (mathematicalSort key (xs.map decode)).head? :=
  (selectedModel key decode).commutes xs

theorem selected_spec (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    FirstMaximum key (xs.map decode) ((selected key decode xs).map decode) := by
  rw [selected_decode]
  exact (mathematicalSort_spec key _).head_spec

theorem selected_none_iff (key : σ → Int) (decode : ρ → σ) (xs : List ρ) :
    selected key decode xs = none ↔ xs = [] :=
  select_eq_none_iff key decode xs

abbrev Raw := Nat × (Int × String)
abbrev Decoded := Int × String

def decode (x : Raw) : Decoded := (x.2.1 - 20, x.2.2)

def winner (xs : List Raw) : Option Raw := selected Prod.fst decode xs

theorem winner_spec (xs : List Raw) :
    FirstMaximum (Prod.fst ∘ decode) xs (winner xs) :=
  selected_representation_spec Prod.fst decode xs

theorem winner_decoded_spec (xs : List Raw) :
    FirstMaximum Prod.fst (xs.map decode) ((winner xs).map decode) :=
  selected_spec Prod.fst decode xs

def sample : List Raw :=
  [(8, (19, "low")), (31, (25, "earlier")), (47, (25, "later")),
    (99, (25, "earlier"))]

theorem sample_winner : winner sample = some (31, (25, "earlier")) := by decide

theorem sample_decoded : (winner sample).map decode = some (5, "earlier") := by
  rw [sample_winner]
  rfl

theorem sample_exact_contract :
    FirstMaximum (Prod.fst ∘ decode) sample (some (31, (25, "earlier"))) := by
  rw [← sample_winner]
  exact winner_spec sample

theorem sample_decoded_contract :
    FirstMaximum Prod.fst (sample.map decode) (some (5, "earlier")) := by
  rw [← sample_decoded]
  exact winner_decoded_spec sample

theorem winner_empty : winner [] = none := rfl

theorem winner_singleton (a : Raw) : winner [a] = some a := rfl

theorem equal_key_distinct_payload :
    winner [(31, (25, "earlier")), (47, (25, "later"))] =
      some (31, (25, "earlier")) := by decide

theorem equal_decoded_distinct_tag :
    winner [(31, (25, "earlier")), (99, (25, "earlier"))] =
      some (31, (25, "earlier")) := by decide

theorem decode_not_injective : ¬ Function.Injective decode := by
  intro h
  have he := h (a₁ := (31, (25, "earlier"))) (a₂ := (99, (25, "earlier"))) rfl
  have hn := congrArg Prod.fst he
  contradiction

def firstChecks : IO Unit := do
  let cases : List (String × List Raw × Option Raw) :=
    [("sample", sample, some (31, (25, "earlier"))),
     ("empty", [], none),
     ("singleton", [(7, (-3, "only"))], some (7, (-3, "only"))),
     ("equal-key", [(31, (25, "earlier")), (47, (25, "later"))],
       some (31, (25, "earlier"))),
     ("equal-decoded", [(31, (25, "earlier")), (99, (25, "earlier"))],
       some (31, (25, "earlier")))]
  for (label, xs, expected) in cases do
    let actual := winner xs
    unless actual == expected do
      throw (IO.userError s!"{label}: got {repr actual}, expected {repr expected}")
    IO.println s!"{label}: {repr actual}"
  unless (winner sample).map decode == some (5, "earlier") do
    throw (IO.userError "decoded sample mismatch")

variable {τ : Type}

def observed (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ)
    (xs : List ρ) : Option τ :=
  (selected key decode xs).map observe

theorem observed_eq_run (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ)
    (xs : List ρ) :
    observed key decode observe xs = (run key decode xs).map observe :=
  congrArg (Option.map observe) (selected_eq_run key decode xs)

theorem observed_contract (key : σ → Int) (decode : ρ → σ) (observe : ρ → τ)
    (xs : List ρ) :
    ∃ result : Option ρ,
      result = selected key decode xs ∧
      result = (composedModel key decode).impl xs ∧
      FirstMaximum (key ∘ decode) xs result ∧
      FirstMaximum key (xs.map decode) (result.map decode) ∧
      observed key decode observe xs = result.map observe :=
  ⟨selected key decode xs, rfl, selected_eq_composed_impl key decode xs,
    selected_representation_spec key decode xs, selected_spec key decode xs, rfl⟩

def tagPayload (x : Raw) : Nat × String := (x.1, x.2.2)

def report (xs : List Raw) : Option (Nat × String) :=
  observed Prod.fst decode tagPayload xs

theorem report_from_winner (xs : List Raw) :
    report xs = (winner xs).map tagPayload := rfl

theorem report_exact_contract (xs : List Raw) :
    ∃ result : Option Raw,
      result = winner xs ∧
      result = (composedModel Prod.fst decode).impl xs ∧
      FirstMaximum (Prod.fst ∘ decode) xs result ∧
      FirstMaximum Prod.fst (xs.map decode) (result.map decode) ∧
      report xs = result.map tagPayload :=
  observed_contract Prod.fst decode tagPayload xs

theorem report_none_iff (xs : List Raw) : report xs = none ↔ xs = [] := by
  rw [report_from_winner, Option.map_eq_none_iff]
  exact selected_none_iff Prod.fst decode xs

theorem sample_report : report sample = some (31, "earlier") := by
  rw [report_from_winner, sample_winner]
  rfl

theorem report_empty : report [] = none := rfl

theorem report_singleton (a : Raw) : report [a] = some (a.1, a.2.2) := rfl

theorem report_equal_key :
    report [(31, (25, "earlier")), (47, (25, "later"))] =
      some (31, "earlier") := by
  rw [report_from_winner, equal_key_distinct_payload]
  rfl

theorem report_equal_decoded :
    report [(31, (25, "earlier")), (99, (25, "earlier"))] =
      some (31, "earlier") := by
  rw [report_from_winner, equal_decoded_distinct_tag]
  rfl

def reportChecks : IO Unit := do
  let cases : List (String × List Raw × Option (Nat × String)) :=
    [("sample-report", sample, some (31, "earlier")),
     ("empty-report", [], none),
     ("singleton-report", [(7, (-3, "only"))], some (7, "only")),
     ("equal-key-report", [(31, (25, "earlier")), (47, (25, "later"))],
       some (31, "earlier")),
     ("equal-decoded-report", [(31, (25, "earlier")), (99, (25, "earlier"))],
       some (31, "earlier"))]
  for (label, xs, expected) in cases do
    let actual := report xs
    unless actual == expected do
      throw (IO.userError s!"{label}: got {repr actual}, expected {repr expected}")
    IO.println s!"{label}: {repr actual}"

end RealizationAuthorTrial.QB

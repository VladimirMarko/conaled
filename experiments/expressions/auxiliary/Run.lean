import Selection

open Auxiliary AuthorSource
open scoped SquareKit.FiniteTheory.Script

def partA := include_str "source.a"
def partB := include_str "source.b"
def partC := include_str "source.c"
theorem partA_eq : partA = String.ofList firstChars := by literal_text
theorem partB_eq : partB = String.ofList nextChars := by literal_text
theorem partC_eq : partC = String.ofList lastChars := by literal_text

def current := partA ++ partB ++ partC

theorem parse : readTokens (scan (firstChars ++ nextChars ++ lastChars) []) = some entries := by
  decide +kernel

theorem read : readFile current.toUTF8 = some entries := by
  unfold current
  rw [read_utf8, String.toList_append, String.toList_append, partA_eq, partB_eq, partC_eq,
    String.toList_ofList, String.toList_ofList, String.toList_ofList]
  exact parse

noncomputable def snap : Snapshot := fun n =>
  if n = root then some actual else if n = auxName then some auxInfo else none

theorem direct : atSite snap root [] [] entries = expectDirect := by decide +kernel
theorem expanded : atSite snap root [⟨site,auxName⟩] [] entries = expectExpanded := by
  decide +kernel

theorem verdicts : ∃ es, readFile current.toUTF8 = some es ∧
    atSite snap root [] [] es = expectDirect ∧
    atSite snap root [⟨site,auxName⟩] [] es = expectExpanded :=
  ⟨entries,read,direct,expanded⟩

#print axioms verdicts

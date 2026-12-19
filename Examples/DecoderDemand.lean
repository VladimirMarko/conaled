import Applications.Matroid.CodeMachine
import Applications.Matroid.SyndromeEvaluation
import Examples.MatroidBlockOrder
import Applications.Matroid.SyndromeHamming

namespace PacketTransfer
open Applications.Matroid FieldPlucker SyndromeDecoder CodeLanguage TrellisOrder

theorem tests_from_states {E : Type} [Fintype E] {r : Nat} (v : E → Fin r → Bit)
    (fee : E → Bit → Int) (p layout : E ≃ Fin (Fintype.card E)) :
    tests layout v fee (List.ofFn p.symm) =
      2 * (Nat.card (States p.symm (dependencySpace v)) - 2) := by
  rw [← trials_tests, trials_vertices,CodeLanguage.state_count]
  omega

theorem residual_iff {E : Type} [Fintype E] {r n : Nat}
    (v : E → Fin r → Bit) (e : Fin n ≃ E) (i : Fin (n+1))
    (x y : dependencySpace v) :
    after e (dependencySpace v) (pre e i x.val) =
      after e (dependencySpace v) (pre e i y.val) ↔
      contribution v (beforeCut e i) x.val = contribution v (beforeCut e i) y.val := by
  rw [after_eq_iff,← stateValue_codeState,← stateValue_codeState,
    (stateValue_injective v _).eq_iff]

open Examples.MatroidBlockOrder

def noise (i : Fin 17) : Bit := if i = 5 then 1 else 0

theorem block_tests (order : Fin 17 ≃ Fin 17) :
    tests p columns (disagreement noise) (List.ofFn order.symm) =
      2 * (Nat.card (States order.symm (dependencySpace columns)) - 2) :=
  tests_from_states columns (disagreement noise) order p

def twin (i : Fin 17) : Bit := if i = 5 ∨ i = 9 then 1 else 0

theorem twin_ok : twin ∈ dependencySpace columns := by
  rw [mem_dependencySpace]
  intro j
  fin_cases j <;> decide +kernel

theorem tied : hammingDist noise twin = 1 ∧ hammingDist noise (0 : Fin 17 → Bit) = 1 := by
  decide +kernel

theorem noise_bad : noise ∉ dependencySpace columns := by
  intro h
  have he := ((mem_dependencySpace _ _).mp h) 1
  revert he
  decide +kernel

theorem least (x : Fin 17 → Bit) (hx : x ∈ dependencySpace columns) :
    1 ≤ hammingDist noise x := by
  by_contra! he
  have eq := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))
  exact noise_bad (eq.symm ▸ hx)

/-- At cut six the two valid words agree on current rejection, but
appending the all-zero suffix leaves just the unpaired bit at five. -/
theorem separates :
    let c := dependencySpace columns
    let u := pre p 6 twin
    let v := pre p 6 0
    let s := post p 6 0
    u ∉ language p c ∧ v ∉ language p c ∧
      s ∉ after p c u ∧ s ∈ after p c v := by
  have short (x : Fin 17 → Bit) : pre p 6 x ∉ language p (dependencySpace columns) := by
    rintro ⟨y,h⟩
    have e := congrArg List.length h
    simp [pre] at e
  refine ⟨short twin,short 0,?_,?_⟩
  · change pre p 6 twin ++ post p 6 0 ∉ language p (dependencySpace columns)
    rw [show pre p 6 twin ++ post p 6 0 = word p noise by decide +kernel,mem_language]
    exact noise_bad
  · change pre p 6 0 ++ post p 6 0 ∈ language p (dependencySpace columns)
    rw [pre,post,List.take_append_drop,mem_language]
    exact Submodule.zero_mem _

/-- Overwriting the last eleven bits is not an operation on recognition
residuals. The distinction at cut six matters again after the edit. -/
theorem overwrite :
    let c := dependencySpace columns
    let edit := fun w : List Bit => w.take 6 ++ post p 6 0
    after p c (word p twin) = after p c (word p 0) ∧
      edit (word p twin) ∉ language p c ∧ edit (word p 0) ∈ language p c := by
  refine ⟨?_,separates.2.2⟩
  apply Language.ext
  intro s
  have terminal (x : Fin 17 → Bit) (hx : x ∈ dependencySpace columns) :
      s ∈ after p (dependencySpace columns) (word p x) ↔ s = [] := by
    constructor
    · intro h
      have l := length_after p (dependencySpace columns) h
      simpa using l
    · rintro rfl
      change word p x ++ [] ∈ language p (dependencySpace columns)
      simpa only [List.append_nil,mem_language] using hx
  rw [terminal twin twin_ok, terminal 0 (Submodule.zero_mem _)]

end PacketTransfer

import Applications.Matroid.SyndromeWork
import Applications.Matroid.SyndromeHamming
import Applications.Matroid.SyndromeBasis

/-! # Binary decoding with redundant parity checks and long words -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidSyndromeDecoder
open Applications.Matroid SyndromeDecoder ColumnReduction FieldPlucker

def repeated (_ : Fin 2) : Fin 3 → Bit := ![1,1,0]
def noise : Fin 2 → Bit := ![1,0]

theorem nearest :
    let w := (decode (Equiv.refl _) repeated (disagreement noise) [0,1]).get
    w ∈ dependencySpace repeated ∧ ∀ u ∈ dependencySpace repeated,
      hammingDist w noise ≤ hammingDist u noise :=
  hamming_optimal (Equiv.refl _) repeated noise (es := [0,1]) (by decide) (by decide)

theorem one_coordinate :
    Module.finrank Bit (CodeState (dependencySpace repeated) (labels [0])) = 1 := by
  rw [← stateBasis_length (Equiv.refl _) repeated [0,1] [0] (by decide)]
  decide +kernel

open CodeTrellis in
/-- Reconstruct the nonzero middle syndrome from its stored coordinates.
To clear both nonzero checks, the last symbol must be one. -/
theorem reconstruct_edge :
    let v := stateGenerators (Equiv.refl _) repeated [0,1] [0]
    let z := repeated 0
    let a := coordinates (Equiv.refl _) v
      (List.finRange (freeLabels (Equiv.refl _) repeated [0,1]).length) z
    let T := canonical (Equiv.refl _) (dependencySpace repeated)
    columnMap v a = z ∧ z ≠ 0 ∧
      ∃ p : T.State (1 : Fin 2).castSucc,
        stateValue repeated (beforeCut (Equiv.refl _) (1 : Fin 2).castSucc) p = columnMap v a ∧
        ∀ b : Bit, T.Edge 1 p b (codeState (dependencySpace repeated)
          (beforeCut (Equiv.refl _) (1 : Fin 2).succ) 0) ↔ b = 1 := by
  intro v z a T
  have hl : z ∈ columnSpan repeated (labels [0]) ⊓ columnSpan repeated (labels [0])ᶜ :=
    ⟨Submodule.subset_span ⟨0,by simp,rfl⟩,Submodule.subset_span ⟨1,by simp,rfl⟩⟩
  have he : columnMap v a = z :=
    (state_coordinates (Equiv.refl _) repeated [0,1] [0] (by decide) hl).1
  have hs : beforeCut (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = labels [0] := by
    ext i
    fin_cases i <;> simp [beforeCut]
  have hm : z ∈ Set.range
      (stateValue repeated (beforeCut (Equiv.refl _) (1 : Fin 2).castSucc)) := by
    rw [stateValue_range,hs]
    exact hl
  obtain ⟨p,hp⟩ := hm
  refine ⟨he,fun h ↦ one_ne_zero (congrFun h 0),p,hp.trans he.symm,?_⟩
  intro b
  refine (edge_iff_syndrome repeated (Equiv.refl _) 1 p b _).trans ?_
  rw [hp,stateValue_codeState]
  have hz : ∀ S, contribution repeated S 0 = 0 := by
    intro S
    rw [contribution,show S.indicator (0 : Fin 2 → Bit) = 0 from Set.indicator_zero _ S,map_zero]
  rw [show (0 : dependencySpace repeated).val = 0 from rfl,hz]
  constructor
  · intro h
    have h0 : (0 : Bit) = 1 + b * 1 := congrFun h 0
    fin_cases b
    · exact (by decide : (0 : Bit) ≠ 1 + 0 * 1) h0 |>.elim
    rfl
  rintro rfl
  funext j
  change (0 : Bit) = repeated 0 j + 1 * repeated 1 j
  fin_cases j <;> decide +kernel

theorem tiny_tie :
    (decode (Equiv.refl _) repeated (disagreement noise) [0,1]).toList = [1,1] := by
  decide +kernel

/-- Adjacent parity checks force all three symbols to agree. -/
def triple : Fin 3 → Fin 2 → Bit := ![![1,0],![1,1],![0,1]]

def parity (_ : Fin 64) (_ : Fin 1) : Bit := 1

theorem parity_width (S : Set (Fin 64)) :
    Module.finrank Bit (CodeState (dependencySpace parity) S) ≤ 1 :=
  state_dimension_le parity S

/-- The unconstrained choice has odd parity. Sacrificing symbol zero
is cheaper than changing any of the other 63 choices. -/
def signedCost (i : Fin 64) (b : Bit) : ℤ :=
  if b = 0 then 0 else if i = 63 then 10 else if i = 0 then -1 else -2

theorem signed_optimum :
    let w := (decode (Equiv.refl _) parity signedCost (List.finRange 64)).get
    w ∈ dependencySpace parity ∧ ∀ u ∈ dependencySpace parity,
      ∑ i, signedCost i (w i) ≤ ∑ i, signedCost i (u i) :=
  decode_optimal (Equiv.refl _) parity signedCost (List.nodup_finRange 64)
    (by simp)

#eval show IO Unit from do
  let layers := prepare (Equiv.refl _) triple [0,1,2]
  for i in List.finRange 3 do
    for b in [0,1] do
      let y := fun j ↦ if j = i then (1 : Bit) - b else b
      let word := result (Equiv.refl _) (run (disagreement y) layers)
      unless word.toList == [b,b,b] do
        throw <| IO.userError "Failed to correct a single disagreement"
  let noChecks : Fin 2 → Fin 0 → Bit := fun _ _ ↦ 0
  unless (decode (Equiv.refl _) noChecks (disagreement noise) [1,0]).toList == [1,0] do
    throw <| IO.userError "An unchecked symbol changed"
  let empty : Fin 0 → Fin 1 → Bit := fun _ _ ↦ 0
  unless (decode (Equiv.refl _) empty (fun _ _ ↦ 0) []).toList == [] do
    throw <| IO.userError "Nonempty answer on empty input"
  let answer := decode (Equiv.refl _) parity signedCost (List.finRange 64)
  unless answer.toList == (0 :: List.replicate 62 1 ++ [0]) do
    throw <| IO.userError "Incorrect minimum-cost parity repair"

end Examples.MatroidSyndromeDecoder

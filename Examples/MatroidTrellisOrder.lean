import Applications.Matroid.TrellisChoice
import Applications.Matroid.ComputedDual

/-! # Ordering and decoding small binary codes -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidTrellisOrder
open Applications.Matroid TrellisOrder SyndromeDecoder ColumnReduction FieldPlucker

/-- A repeated nonzero column, a loop, a coloop and a redundant check. -/
def checks : Fin 4 → Fin 3 → Bit :=
  ![![1,1,0],![0,0,0],![1,1,0],![0,0,1]]

def p := Equiv.refl (Fin 4)

def fee (i : Fin 4) (b : Bit) : ℤ := if b = 0 then 0 else ![-3,-1,2,-7] i

theorem same_order (o : Objective) :
    optimize p (readDual p (computedDual p checks [0,1,2,3])) o = optimize p checks o :=
  optimize_dual _ _ _ (computedDual_rowSpace _ _ _ (by decide)) _

theorem word_minimum :
    let w := (orderedDecode p checks fee .tests).get
    w ∈ dependencySpace checks ∧ ∀ u ∈ dependencySpace checks,
      ∑ i, fee i (w i) ≤ ∑ i, fee i (u i) :=
  orderedDecode_optimal _ _ _ _

theorem candidate_minimum (e : Fin 4 ≃ Fin 4) :
    tests p checks fee (optimize p checks .tests).order ≤
      tests p checks fee (List.ofFn e) :=
  tests_optimal _ _ _ _

#eval show IO Unit from do
  let a := optimize p checks .peak
  let b := optimize p checks .tests
  let c := bestAtPeak p checks
  unless a.value == 1 && b.value == 10 && c.value == 10 do
    throw <| IO.userError "Wrong optimum for parallel columns"
  unless evaluate p checks .peak [0,1,2,3] == a.value &&
      evaluate p checks .peak [0,2,1,3] == a.value do
    throw <| IO.userError "Expected two minimum-peak orders"
  unless tests p checks fee [0,1,2,3] == 12 && tests p checks fee [0,2,1,3] == 10 do
    throw <| IO.userError "Interleaving the loop should increase work"
  let dual := computedDual p checks [0,1,2,3]
  let d := optimize p (readDual p dual) .tests
  unless d.order == b.order && d.value == b.value do
    throw <| IO.userError "Dual representation changed the chosen order"
  unless (orderedDecode p checks fee .tests).toList == [1,1,1,0] do
    throw <| IO.userError "Unexpected minimum-cost word"
  let none : Fin 0 → Fin 0 → Bit := fun _ _ ↦ 0
  let z := optimize (Equiv.refl _) none .tests
  unless z.order == [] && z.value == 0 do
    throw <| IO.userError "Empty order"
  let pairs : Fin 4 → Fin 2 → Bit := ![![1,0],![0,1],![1,0],![0,1]]
  unless (optimize p pairs .peak).value == 1 && (optimize p pairs .tests).value == 12 do
    throw <| IO.userError "Disconnected pairs should be processed separately"

end Examples.MatroidTrellisOrder

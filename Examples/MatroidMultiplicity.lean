import Applications.Matroid.SyndromeMultiplicity
import Applications.Matroid.SyndromeScores

/-! # A repeated check, a free bit and a redundant syndrome coordinate -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidMultiplicity
open Applications.Matroid SyndromeDecoder FieldPlucker Convolution

def columns (i : Fin 3) (j : Fin 2) : Bit := if i = 2 ∨ j = 1 then 0 else 1
def fee (i : Fin 3) (b : Bit) : ℤ := if i = 2 then -3 else if b = 1 then -1 else 0
def order := Equiv.refl (Fin 3)

example (z : Fin 2 → Bit) :
    (optimum columns fee (List.ofFn order) z).count = 1 ↔ ∃! w, OptimalWord columns fee z w :=
  unique_iff columns fee order z

/-- The chosen witness contributes one of the counted words. -/
example :
    let w := (decode order columns fee (List.ofFn order)).get
    OptimalWord columns fee 0 w := by
  have h := witness order columns fee (List.nodup_ofFn.mpr order.injective)
    (fun i => List.mem_ofFn.mpr (order.surjective i))
  exact (optimalWord_iff columns fee order _ _).mpr ⟨h.1,h.2.symm⟩

def reachable (z : Fin 2 → Bit) : Bool :=
  decide (0 < weighted columns (fun _ _ => (1 : ℕ)) (List.ofFn order) (.ofAdd z))

example (z : Fin 2 → Bit) : reachable z = true ↔ ∃ w, columnMap columns w = z := by
  rw [reachable,decide_eq_true_eq,assignment_count,Finset.card_pos]
  simp [Finset.Nonempty]

#eval show IO Unit from do
  let xs := List.ofFn order
  let odd : Fin 2 → Bit := fun j => if j = 0 then 1 else 0
  let missing : Fin 2 → Bit := fun _ => 1
  for (z,want) in [(0,CostCount.hit (-5) 1),(odd,.hit (-4) 3),(missing,.impossible)] do
    let x := optimum columns fee xs z
    unless x == want && x.cost == score columns fee xs z && reachable z == (x.count > 0) do
      throw <| IO.userError "Wrong cost, multiplicity or support"
    IO.println s!"optimum={repr x.cost} count={x.count}"
  let free := fun (_ : Fin 1) (_ : Fin 1) => (0 : Bit)
  let tie := fun (_ : Fin 1) (_ : Bit) => (-2 : ℤ)
  let unique := fun (_ : Fin 1) (b : Bit) => if b = 1 then (-2 : ℤ) else 0
  unless optimum free tie [0] 0 == .hit (-2) 1 &&
      optimum free unique [0] 0 == .hit (-2) 0 &&
      optimum free tie [] 0 == .hit 0 0 &&
      weighted free (fun _ _ => (1 : ℕ)) [0] 1 == 2 &&
      weighted free (fun _ _ => (1 : Bit)) [0] 1 == 0 do
    throw <| IO.userError "Tie, empty assignment or characteristic-two cancellation"

end Examples.MatroidMultiplicity

import Applications.Matroid.BlockChoice

/-! # Charged choices and repeated columns in the trellis search -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidBlockOrder
open Applications.Matroid TrellisOrder SyndromeDecoder

/-- Ties on empty tail costs alone would choose label zero first. -/
example : (SubsetOrder.solve (Equiv.refl (Fin 2)) (fun _ t => t)
    (fun x xs t => if xs.isEmpty then t else 1 - x.val + t)).order = [1,0] := by decide

def tag (i : Fin 17) : Fin 6 :=
  (#[0,0,0,0,0,1,1,1,1,1,2,2,3,3,4,4,5] : Array (Fin 6))[i.val]'i.isLt

def parts (b : Fin 6) := (List.finRange 17).filter (fun i => tag i == b)

def bits (b : Fin 6) : ℕ := (#[1,2,4,7,3,5] : Array ℕ)[b.val]'b.isLt

example : ∀ i : Fin 17, bits (tag i) =
    (#[1,1,1,1,1,2,2,2,2,2,4,4,7,7,3,3,5] : Array ℕ)[i.val]'i.isLt := by decide

def columns (i : Fin 17) (j : Fin 3) : Bit :=
  if (bits (tag i)).testBit j.val then 1 else 0

theorem fibres : Fibres parts tag where
  nonempty := by decide
  nodup _ := (List.nodup_finRange _).filter _
  mem _ _ := by simp [parts]

theorem mixed : Mixed (FieldPlucker.dependencySpace columns) tag :=
  mixed_of_columns _ (fun x y h => by unfold columns; rw [h])

def p := Equiv.refl (Fin 17)
def q := Equiv.refl (Fin 6)

theorem same_value (o : Objective) :
    (optimizeBlocks p q parts columns o).value = (optimize p columns o).value :=
  blocks_eq _ _ _ _ _ fibres mixed

theorem same_constrained :
    (blocksAtPeak p q parts columns).value = (bestAtPeak p columns).value :=
  blocksAtPeak_eq _ _ _ _ fibres mixed

#eval show IO Unit from do
  let small : Fin 3 → Fin 1 → Bit := fun i _ => if i.val == 1 then 0 else 1
  let a := Equiv.refl (Fin 3)
  let b := Equiv.refl (Fin 2)
  let sets := fun i : Fin 2 => if i.val == 0 then [0,2] else [1]
  for o in [Objective.peak,.tests,.penalized 0 5] do
    let r := optimizeBlocks a b sets small o
    unless r.value == (optimize a small o).value && r.value == evaluate a small o r.order do
      throw <| IO.userError "Wrong block price"
  let z := Equiv.refl (Fin 0)
  let empty := optimizeBlocks z z Fin.elim0 (fun _ _ : Fin 0 => (0 : Bit)) .tests
  unless empty.value == 0 && empty.order == [] do
    throw <| IO.userError "Empty block order"

end Examples.MatroidBlockOrder

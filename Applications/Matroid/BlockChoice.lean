import Applications.Matroid.BlockOrder
import Applications.Matroid.TrellisChoice

/-! # Minimizing binary decoder work at minimum width by blocks -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker FieldPlucker.CodeTrellis SubsetOrder SyndromeDecoder
variable {E B : Type*} {n m r : ℕ} {tag : E → B}

theorem mixed_of_columns {k : Type*} [Field k] [Fintype E] (v : E → Fin r → k)
    (he : ∀ x y, tag x = tag y → v x = v y) : Mixed (dependencySpace v) tag := by
  intro b
  right
  rw [← coordinateMatroid_codeDual,← rowSpace_orthogonal]
  change Parallel (coordinateMatroid (codeDual (codeDual (rowSpace v)))) _ _
  rw [codeDual_twice]
  intro x y hx hy
  apply closure_of_equal
  intro w hw
  obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear v w).mp hw
  rw [← hL,← hL,he y x (hy.trans hx.symm)]

variable [DecidableEq E] (p : E ≃ Fin n) (q : B ≃ Fin m) (parts : B → List E)
  (v : E → Fin r → Bit)

omit [DecidableEq E] in
/-- A feasible width bounds the work without revisiting individual cuts. -/
theorem work_bound {k : Type*} [Field k] (C : Submodule k (E → k))
    (xs : List E) (w : ℕ) (hw : price C .peak xs ≤ w) :
    price C .tests xs ≤ xs.length * (2 * 2^w) := by
  induction xs with
  | nil => simp [price,score]
  | cons x xs ih =>
    rw [price_cons,charge,max_le_iff] at hw
    rw [price_cons,charge,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
    exact Nat.add_le_add (ih hw.2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw.1))

def widthCap (size w : ℕ) : Objective := .penalized w (size * (2 * 2^w) + 1)

def blockCap : Objective :=
  widthCap n (optimizeBlocks p q parts v .peak).value

def blocksAtPeak : Entry E := optimizeBlocks p q parts v (blockCap p q parts v)

variable [Fintype E] (hf : Fibres parts tag) (h : Mixed (dependencySpace v) tag)
include hf h

local notation "D" => dependencySpace v
local notation "cap" => blockCap p q parts v
local notation "eB" => blockPermutation p q parts v cap hf h

theorem blocks_attain (o : Objective) :
    (optimizeBlocks p q parts v o).value =
      price D o (List.ofFn (blockPermutation p q parts v o hf h)) := by
  rw [blockPermutation_order]
  exact (blocks_optimal p q parts v o hf h).exact_value

theorem blocks_peak : orderWidth eB D = (optimize p v .peak).value := by
  rw [← peak_eq]
  apply le_antisymm _ (minimum p v .peak _)
  rw [← blocks_eq p q parts v .peak hf h]
  apply below_penalty D _ (p := n * (2 * 2^(optimizeBlocks p q parts v .peak).value) + 1)
  change price D cap _ < _
  rw [← blocks_attain,blocks_eq p q parts v cap hf h]
  refine (minimum p v cap (blockPermutation p q parts v .peak hf h)).trans_lt ?_
  have hw := (blocks_attain p q parts v hf h .peak).symm.le
  unfold blockCap widthCap
  rw [no_penalty D _ hw]
  have bound := work_bound D _ _ hw
  rw [List.length_ofFn] at bound
  exact Nat.lt_succ_of_le bound

variable (fee : E → Bit → ℤ)

theorem blocks_tests : tests p v fee (List.ofFn eB) = (blocksAtPeak p q parts v).value := by
  have hw := blocks_peak p q parts v hf h
  rw [← peak_eq,← blocks_eq p q parts v .peak hf h] at hw
  rw [tests_eq,blocksAtPeak,blocks_attain p q parts v hf h]
  exact (no_penalty D _ hw.le _).symm

theorem blocks_minimum (e : Fin n ≃ E) (he : orderWidth e D = (optimize p v .peak).value) :
    (blocksAtPeak p q parts v).value ≤ tests p v fee (List.ofFn e) := by
  rw [tests_eq,blocksAtPeak,blocks_eq p q parts v cap hf h]
  rw [← peak_eq,← blocks_eq p q parts v .peak hf h] at he
  exact (minimum p v cap e).trans_eq (no_penalty D _ he.le _)

/-- The two peak witnesses may induce different penalties. -/
theorem blocksAtPeak_eq : (blocksAtPeak p q parts v).value = (bestAtPeak p v).value := by
  let f : E → Bit → ℤ := fun _ _ => 0
  apply le_antisymm
  · exact (blocks_minimum p q parts v hf h f _ (constrained_peak p v)).trans_eq
      (constrained_tests p v f)
  exact (constrained_minimum p v f _ (blocks_peak p q parts v hf h)).trans_eq
    (blocks_tests p q parts v hf h f)

end Applications.Matroid.TrellisOrder

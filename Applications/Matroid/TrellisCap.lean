import Applications.Matroid.BlockChoice

/-! # Minimum candidate count at a supplied state dimension -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker FieldPlucker.CodeTrellis SubsetOrder SyndromeDecoder

variable {E B : Type*} {n m r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)
  (fee : E → Bit → ℤ) (solve : Objective → Entry E)

/-- A single search suffices even when no order fits. -/
def chooseAt (_p : E ≃ Fin n) (search : Objective → Entry E) (w : ℕ) : Option (Entry E) :=
  let a := search (widthCap n w)
  if a.value ≤ n * (2 * 2^w) then some a else none

def decodeAt (w : ℕ) : Option (Vector Bit n) :=
  (chooseAt p solve w).map fun a => decode p v fee a.order

variable [DecidableEq E] [Fintype E]
local notation "C" => dependencySpace v

/-- Both searches must attain the global price, including on infeasible inputs. -/
def ExactSearch (layout : E ≃ Fin n) (v : E → Fin r → Bit)
    (search : Objective → Entry E) : Prop :=
  ∀ o, (search o).value = (optimize layout v o).value ∧
    ∃ e : Fin n ≃ E, List.ofFn e = (search o).order ∧
      (search o).value = price (dependencySpace v) o (List.ofFn e)

theorem exact_full : ExactSearch p v (optimize p v) :=
  fun o => ⟨rfl,permutation p v o,permutation_order p v o,attained p v o⟩

variable (q : B ≃ Fin m) (parts : B → List E) {tag : E → B}

theorem exact_blocks (hf : Fibres parts tag) (h : Mixed C tag) :
    ExactSearch p v (optimizeBlocks p q parts v) :=
  fun o => ⟨blocks_eq p q parts v o hf h,blockPermutation p q parts v o hf h,
    blockPermutation_order p q parts v o hf h,blocks_attain p q parts v hf h o⟩

theorem blocks_agree (hf : Fibres parts tag) (h : Mixed C tag) (w : ℕ) :
    (chooseAt p (optimizeBlocks p q parts v) w).map Entry.value =
      (chooseAt p (optimize p v) w).map Entry.value := by
  simp only [chooseAt,blocks_eq p q parts v _ hf h]
  split <;> simp [blocks_eq p q parts v _ hf h]

variable {solve} (hs : ExactSearch p v solve) {w : ℕ}
include hs

private theorem affordable (e : Fin n ≃ E) (he : orderWidth e C ≤ w) :
    (solve (widthCap n w)).value ≤ tests p v fee (List.ofFn e) ∧
      tests p v fee (List.ofFn e) ≤ n * (2 * 2^w) := by
  rw [tests_eq]
  rw [← peak_eq] at he
  rw [(hs _).1]
  have hb := work_bound C _ w he
  rw [List.length_ofFn] at hb
  exact ⟨(minimum p v (widthCap n w) e).trans_eq (no_penalty C _ he _),hb⟩

private theorem fits (h : (solve (widthCap n w)).value ≤ n * (2 * 2^w)) :
    ∃ e : Fin n ≃ E, List.ofFn e = (solve (widthCap n w)).order ∧
      orderWidth e C ≤ w ∧ tests p v fee (List.ofFn e) = (solve (widthCap n w)).value := by
  obtain ⟨e,he,ha⟩ := (hs (widthCap n w)).2
  rw [ha] at h
  have hw := below_penalty C _ (Nat.lt_succ_of_le h)
  refine ⟨e,he,?_,?_⟩
  · rwa [← peak_eq]
  rw [tests_eq,ha]
  exact (no_penalty C _ hw _).symm

theorem chooseAt_none : chooseAt p solve w = none ↔ ¬ ∃ e : Fin n ≃ E, orderWidth e C ≤ w := by
  unfold chooseAt
  dsimp only
  split
  · rename_i h
    obtain ⟨e,_,hw,_⟩ := fits p v (fun _ _ => 0) hs h
    simp [show ∃ e : Fin n ≃ E, orderWidth e C ≤ w from ⟨e,hw⟩]
  rename_i h
  refine iff_of_true rfl ?_
  rintro ⟨e,he⟩
  have hb := affordable p v (fun _ _ => 0) hs e he
  exact h (hb.1.trans hb.2)

theorem chooseAt_some {a : Entry E} (h : chooseAt p solve w = some a) :
    (∃ e : Fin n ≃ E, List.ofFn e = a.order ∧ orderWidth e C ≤ w) ∧
    tests p v fee a.order = a.value ∧
    ∀ e : Fin n ≃ E, orderWidth e C ≤ w → a.value ≤ tests p v fee (List.ofFn e) := by
  unfold chooseAt at h
  dsimp only at h
  split at h
  · rename_i hb
    cases h
    obtain ⟨e,he,hw,ht⟩ := fits p v fee hs hb
    rw [he] at ht
    exact ⟨⟨e,he,hw⟩,ht,fun f hf => (affordable p v fee hs f hf).1⟩
  contradiction

theorem decodeAt_optimal {x : Vector Bit n} (h : decodeAt p v fee solve w = some x) :
    let y := x.get ∘ p
    y ∈ C ∧ ∀ u ∈ C, ∑ e, fee e (y e) ≤ ∑ e, fee e (u e) := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e,he,_⟩ := (chooseAt_some p v fee hs ha).1
  rw [← he]
  exact decode_optimal p v fee (List.nodup_ofFn.mpr e.injective)
    (fun x => List.mem_ofFn.mpr (e.surjective x))

end Applications.Matroid.TrellisOrder

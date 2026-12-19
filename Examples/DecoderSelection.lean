import Examples.DecoderReplay
import Applications.Matroid.SyndromeMultiplicity

/-! A score and a count do not determine which minimizer is returned. -/
namespace PacketTransfer
open Applications.Matroid ColumnReduction FieldPlucker SyndromeDecoder TrellisOrder
open Examples.MatroidBlockOrder

variable {E : Type} [Fintype E] {n r : ℕ} (layout : E ≃ Fin n)
  (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

def picked (order : Fin n ≃ E) :=
  (decode layout v fee (List.ofFn order)).get ∘ layout

theorem optimal (order : Fin n ≃ E) :
    OptimalWord v fee 0 (picked layout v fee order) := by
  have hd := List.nodup_ofFn.mpr order.injective
  have hc (i) : i ∈ List.ofFn order := List.mem_ofFn.mpr (order.surjective i)
  obtain ⟨valid,winning⟩ := witness layout v fee hd hc
  exact (optimalWord_iff v fee order 0 _).mpr ⟨valid,winning.symm⟩

theorem unique_transport (a b : Fin n ≃ E)
    (h : (optimum v fee (List.ofFn a) 0).count = 1) :
    picked layout v fee a = picked layout v fee b :=
  ((unique_iff v fee a 0).mp h).unique (optimal layout v fee a) (optimal layout v fee b)

theorem order_count (a b : Fin n ≃ E) :
    (optimum v fee (List.ofFn a) 0).count = (optimum v fee (List.ofFn b) 0).count := by
  classical
  rw [optimum_count, optimum_count]

abbrev Best := OptimalWord columns (disagreement noise) 0

theorem best_iff (x : Fin 17 → Bit) :
    Best x ↔ x ∈ dependencySpace columns ∧ hammingDist noise x = 1 := by
  constructor
  · rintro ⟨hx,best⟩
    have h := best twin twin_ok
    rw [disagreement_sum,disagreement_sum,hammingDist_comm x,hammingDist_comm twin,tied.1] at h
    exact ⟨hx,le_antisymm (by exact_mod_cast h) (least x hx)⟩
  · rintro ⟨hx,d⟩
    refine ⟨hx,fun y hy => ?_⟩
    rw [disagreement_sum,disagreement_sum,hammingDist_comm x,hammingDist_comm y,d]
    exact_mod_cast least y hy

def repair (i : Fin 17) : Fin 17 → Bit := noise + Pi.single i 1

theorem one_change (x : Fin 17 → Bit) (h : hammingDist noise x = 1) :
    ∃ i, repair i = x := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have key (j) : noise j ≠ x j ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  refine ⟨i,?_⟩
  funext j
  by_cases e : j = i
  · subst j
    have binary : ∀ a b : Bit, a ≠ b → a + 1 = b := by decide
    simpa [repair] using binary _ _ ((key i).mpr rfl)
  · simp [repair,Pi.single_eq_of_ne e,not_ne_iff.mp (mt (key j).mp e)]

def parallel : Finset (Fin 17) := {5,6,7,8,9}

theorem repair_iff (i : Fin 17) : Best (repair i) ↔ i ∈ parallel := by
  rw [best_iff]
  change columnMap columns (noise + Pi.single i 1) = 0 ∧ _ ↔ _
  have single : noise = Pi.single 5 1 := by funext j; simp [noise,Pi.single_apply]
  rw [map_add, single, Recovery.columnMap_single, Recovery.columnMap_single]
  revert i
  decide +kernel

theorem five (order : Fin 17 ≃ Fin 17) :
    (optimum columns (disagreement noise) (List.ofFn order) 0).count = 5 := by
  classical
  rw [optimum_count]
  have all : Finset.univ.filter Best = parallel.image repair := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i,rfl⟩ := one_change x ((best_iff x).mp hx).2
      exact ⟨i,(repair_iff i).mp hx,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (repair_iff i).mpr hi
  have inj : Function.Injective repair := by
    intro i j h
    by_contra ne
    have e := congrFun (add_left_cancel h : (Pi.single i 1 : Fin 17 → Bit) = Pi.single j 1) i
    simp [Pi.single_eq_of_ne ne] at e
  change (Finset.univ.filter Best).card = _
  rw [all,Finset.card_image_of_injective _ inj]
  decide

def swapFirst : Fin 17 ≃ Fin 17 := Equiv.swap 0 5

def select (order : Fin 17 ≃ Fin 17) := picked p columns (disagreement noise) order

theorem fixed_choice : select p = twin := by
  apply funext
  decide +kernel

theorem changed_choice : select swapFirst = 0 := by
  apply funext
  decide +kernel

theorem fixed_price (order : Fin 17 ≃ Fin 17) :
    score columns (disagreement noise) (List.ofFn order) 0 = 1 := by
  have h := optimal p columns (disagreement noise) order
  rw [← ((optimalWord_iff _ _ order _ _).mp h).2,disagreement_sum,hammingDist_comm,
    ((best_iff _).mp h).2]
  rfl

def summary (order : Fin 17 ≃ Fin 17) :=
  (score columns (disagreement noise) (List.ofFn order) 0,
   (optimum columns (disagreement noise) (List.ofFn order) 0).count)

theorem insufficient : ¬ ∃ f : WithTop ℤ × ℕ → Fin 17 → Bit,
    ∀ order, f (summary order) = select order := by
  rintro ⟨f,h⟩
  have e : summary p = summary swapFirst := by simp only [summary,five,fixed_price]
  have eq := (h p).symm.trans ((congrArg f e).trans (h swapFirst))
  rw [fixed_choice,changed_choice] at eq
  exact (by decide : twin 5 ≠ 0) (congrFun eq 5)

/-- A received codeword has a unique cost-zero minimizer. -/
theorem noiseless :
    (optimum columns (disagreement 0) (List.ofFn swapFirst) 0).count = 1 ∧
    picked p columns (disagreement 0) p = picked p columns (disagreement 0) swapFirst := by
  have one : (optimum columns (disagreement 0) (List.ofFn p) 0).count = 1 := by
    apply (unique_iff _ _ _ _).mpr
    refine ⟨0,⟨map_zero _,?_⟩,?_⟩
    · intro y _
      rw [disagreement_sum,disagreement_sum,hammingDist_self]
      exact_mod_cast Nat.zero_le _
    · intro y hy
      have h := hy.2 0 (map_zero _)
      rw [disagreement_sum,disagreement_sum,hammingDist_self] at h
      exact hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast h))
  exact ⟨(order_count columns (disagreement 0) swapFirst p).trans one,
    unique_transport p columns (disagreement 0) p swapFirst one⟩

end PacketTransfer

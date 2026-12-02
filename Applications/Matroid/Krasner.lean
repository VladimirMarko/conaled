import Applications.Matroid.GrassmannPlucker
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic

/-! # Krasner coefficients

The nonzero-count predicate retains repeated summands. It is distinct from the
smaller null set of the tract whose only nonempty null sums have two terms.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid.Coefficients

abbrev Krasner := WithZero PUnit

namespace Krasner

theorem eq_zero_or_one (a : Krasner) : a = 0 ∨ a = 1 := by
  induction a using WithZero.cases_on with
  | zero => exact Or.inl rfl
  | coe a => exact Or.inr (by cases a; rfl)

 theorem eq_one_of_ne_zero {a : Krasner} (ha : a ≠ 0) : a = 1 :=
  (eq_zero_or_one a).resolve_left ha

noncomputable instance nullRelation : NullRelation Krasner := ⟨fun s => nonzeroCount s ≠ 1⟩

 theorem null_iff (s : Multiset Krasner) : IsNull s ↔ nonzeroCount s ≠ 1 := Iff.rfl

instance band : Band Krasner where
  empty := by simp [null_iff]
  zero_cons s := by simp [null_iff, nonzeroCount_cons]
  add hs ht := by
    rw [null_iff, nonzeroCount_add]
    rw [null_iff] at hs ht
    omega
  scale a {s} hs := by
    rcases eq_zero_or_one a with rfl | rfl
    · simpa only [zero_mul, null_iff, nonzeroCount_zero_map] using (by decide : (0 : ℕ) ≠ 1)
    · simpa using hs
  unique_partner a := by
    refine ⟨a, ?_, ?_⟩
    · rcases eq_zero_or_one a with rfl | rfl <;>
        simp [null_iff, nonzeroCount_cons]
    · intro b h
      rcases eq_zero_or_one a with rfl | rfl <;>
        rcases eq_zero_or_one b with rfl | rfl <;>
        simp_all [null_iff, nonzeroCount_cons]

instance tract : Tract Krasner := tractOfBand Krasner

@[simp] theorem epsilon_eq_one : Tract.epsilon (F := Krasner) = 1 :=
  eq_one_of_ne_zero Tract.epsilon_ne_zero

/-- Nonzero support as a multiplicative map. It is not generally injective. -/
noncomputable def supportMap (F : Type*) [CommGroupWithZero F] : F →*₀ Krasner := by
  classical
  exact {
    toFun := fun a => if a = 0 then 0 else 1
    map_zero' := by simp
    map_one' := by simp
    map_mul' := fun a b => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] }

@[simp] theorem supportMap_eq_zero {F : Type*} [CommGroupWithZero F] (a : F) :
    supportMap F a = 0 ↔ a = 0 := by
  classical
  simp [supportMap]

/-- Erasing coefficients to Krasner preserves every tract null relation. -/
noncomputable def support (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] :
    Hom F Krasner where
  toMonoidWithZeroHom := supportMap F
  map_null {s} hs := by
    change nonzeroCount (s.map (supportMap F)) ≠ 1
    rw [nonzeroCount_map (supportMap F) (supportMap_eq_zero)]
    exact Tract.nonzeroCount_ne_one s hs

@[simp] theorem support_apply {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    (a : F) : support F a = supportMap F a := rfl

end Krasner
namespace PairNull
/-- The smaller tract null set: zero or exactly two nonzero summands. -/
@[instance_reducible] noncomputable def relation : NullRelation Krasner :=
  ⟨fun s => nonzeroCount s = 0 ∨ nonzeroCount s = 2⟩

attribute [local instance] relation

 theorem null_iff (s : Multiset Krasner) :
    IsNull s ↔ nonzeroCount s = 0 ∨ nonzeroCount s = 2 := Iff.rfl

instance tract : Tract Krasner where
  empty := by simp [null_iff]
  zero_cons s := by simp [null_iff, nonzeroCount_cons]
  one_not_null := by simp [null_iff]
  scale a {s} hs := by
    have ha : (a : Krasner) = 1 := Krasner.eq_one_of_ne_zero a.ne_zero
    simpa only [ha, one_mul, Multiset.map_id'] using hs
  unique_partner_one := by
    refine ⟨1, ?_, ?_⟩
    · simp [null_iff, nonzeroCount_cons]
    · intro b hb
      rcases Krasner.eq_zero_or_one b with rfl | rfl
      · simp [null_iff, nonzeroCount_cons] at hb
      · rfl

 theorem pair_null : IsNull ((1 : Krasner) ::ₘ 1 ::ₘ 0) := by
  simp [null_iff, nonzeroCount_cons]

 theorem four_not_null : ¬ IsNull ((1 : Krasner) ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0) := by
  simp [null_iff, nonzeroCount_cons]

/-- Tract axioms do not entail additive closure of null sums. -/
theorem not_band : ¬ Band Krasner := by
  intro h
  let := h
  have hn := Band.add pair_null pair_null
  exact four_not_null (by simpa using hn)
end PairNull

end Applications.Matroid.Coefficients

namespace Applications.Matroid.KrasnerRecovery
open Set
variable {α : Type*} {M : _root_.Matroid α} {B C : Set α} {e f : α}

/-- Exact identification of the simultaneous basis-exchange indices with a
fundamental circuit/cocircuit intersection. The distinguished index is retained. -/
theorem mem_exchange_inter_iff (hB : M.IsBase B) (hC : M.IsBase C) (he : e ∈ C \ B) :
    f ∈ M.fundCircuit e B ∩ M.fundCocircuit e C ↔
      f = e ∨ (f ∈ B \ C ∧ M.IsBase (insert e B \ {f}) ∧
        M.IsBase (insert f C \ {e})) := by
  have hecl : e ∈ M.closure B := by rw [hB.closure_eq]; exact hC.subset_ground he.1
  by_cases hfe : f = e
  · subst f
    simp [M.mem_fundCircuit, M.mem_fundCocircuit]
  constructor
  · rintro ⟨hf1,hf2⟩
    have hfB : f ∈ B := ((M.fundCircuit_subset_insert e B) hf1).resolve_left hfe
    have hfC : f ∉ C := (((M.fundCocircuit_subset_insert_compl e C) hf2).resolve_left hfe).2
    have hfcl : f ∈ M.closure C := by rw [hC.closure_eq]; exact hB.subset_ground hfB
    have hIB := (hB.indep.mem_fundCircuit_iff hecl he.2).mp hf1
    have hIC := (hC.indep.mem_fundCircuit_iff hfcl hfC).mp
      (hC.mem_fundCocircuit_iff_mem_fundCircuit.mp hf2)
    exact Or.inr ⟨⟨hfB,hfC⟩, hB.exchange_isBase_of_indep' hfB he.2 hIB,
      hC.exchange_isBase_of_indep' he.1 hfC hIC⟩
  · rintro (h | ⟨hf,hB',hC'⟩)
    · exact False.elim (hfe h)
    have hfcl : f ∈ M.closure C := by rw [hC.closure_eq]; exact hB.subset_ground hf.1
    exact ⟨(hB.indep.mem_fundCircuit_iff hecl he.2).mpr hB'.indep,
      hC.mem_fundCocircuit_iff_mem_fundCircuit.mpr
        ((hC.indep.mem_fundCircuit_iff hfcl hf.2).mpr hC'.indep)⟩

/-- Simultaneous exchange follows from the circuit/cocircuit intersection law. -/
theorem simultaneous_exchange (hB : M.IsBase B) (hC : M.IsBase C) (he : e ∈ C \ B) :
    ∃ f ∈ B \ C, M.IsBase (insert e B \ {f}) ∧ M.IsBase (insert f C \ {e}) := by
  have hCircuit := hB.fundCircuit_isCircuit (hC.subset_ground he.1) he.2
  have hCocircuit := _root_.Matroid.fundCocircuit_isCocircuit he.1 hC
  have hn := hCircuit.isCocircuit_inter_nontrivial hCocircuit
    ⟨e, M.mem_fundCircuit e B, M.mem_fundCocircuit e C⟩
  obtain ⟨f,hf,hfe⟩ := hn.exists_ne e
  rcases (mem_exchange_inter_iff hB hC he).mp hf with h | h
  · exact False.elim (hfe h)
  · exact ⟨f,h⟩
end Applications.Matroid.KrasnerRecovery

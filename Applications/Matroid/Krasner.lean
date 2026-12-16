import Applications.Matroid.GrassmannPlucker
import Applications.Matroid.CircuitElimination
import Applications.Matroid.SubmodularRank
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

abbrev Krasner := WithZero PUnit.{1}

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

namespace Applications.Matroid.KrasnerRecovery
open Set Coefficients
variable {α : Type*} (M : _root_.Matroid α) [M.Finite]

omit [M.Finite] in
/-- Every native basis has the finite rank used to index its coordinates. -/
theorem base_ncard {B : Set α} (hB : M.IsBase B) : B.ncard = M.eRank.toNat := by
  rw [Set.ncard_def, hB.encard_eq_eRank]

/-- Enumerate a finite native basis without choosing an order on ambient labels. -/
theorem base_tuple {B : Set α} (hB : M.IsBase B) :
    ∃ x : Fin M.eRank.toNat → α, Function.Injective x ∧ Set.range x = B := by
  classical
  let := hB.finite.fintype
  have hc : Fintype.card B = M.eRank.toNat := by
    simpa only [Set.ncard, ← Set.coe_fintypeCard, ENat.toNat_natCast] using base_ncard M hB
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext a
  constructor
  · rintro ⟨i,rfl⟩; exact (e.symm i).property
  · intro ha; exact ⟨e ⟨a,ha⟩, by simp⟩

omit [M.Finite] in
theorem injective_of_base_range {x : Fin M.eRank.toNat → α}
    (hx : M.IsBase (Set.range x)) : Function.Injective x := by
  classical
  let := (Set.finite_range x).fintype
  have hc : Fintype.card (Fin M.eRank.toNat) = Fintype.card (Set.range x) := by
    simpa only [Set.ncard, ← Set.coe_fintypeCard, ENat.toNat_natCast, Fintype.card_fin]
      using (base_ncard M hx).symm
  have hi := ((Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization x)).mpr
    ⟨Set.rangeFactorization_surjective, hc⟩).injective
  exact fun _ _ h => hi (Subtype.ext h)

variable (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- The basis indicator is alternating when swaps preserve values.
Its Plücker relations still need to be checked in the target tract. -/
noncomputable def basisIndicator (he : Tract.epsilon (F := F) = 1) :
    PluckerCoordinates F α M.eRank.toNat := by
  classical
  exact {
    toFun x := if M.IsBase (Set.range x) then 1 else 0
    nonzero := by
      classical
      obtain ⟨B,hB⟩ := M.exists_isBase
      obtain ⟨x,_,hx⟩ := base_tuple M hB
      exact ⟨x,by simp [hx,hB]⟩
    repeated x i j hij he := by
      classical
      have hn : ¬ M.IsBase (Set.range x) := fun h => hij (injective_of_base_range M h he)
      simp [hn]
    swap x i j _ := by
      classical
      have hr : Set.range (x ∘ Equiv.swap i j) = Set.range x :=
        (Equiv.swap i j).surjective.range_comp x
      simp [hr,he]
  }

variable (he : Tract.epsilon (F := F) = 1)

theorem basisIndicator_ne_zero (x : Fin M.eRank.toNat → α) :
    basisIndicator M F he x ≠ 0 ↔ M.IsBase (Set.range x) := by
  classical
  simp [basisIndicator]

theorem basisIndicator_isBase (B : Set α) :
    (basisIndicator M F he).IsBase B ↔ M.IsBase B := by
  constructor
  · rintro ⟨x,rfl,hx⟩; exact (basisIndicator_ne_zero M F he x).mp hx
  · intro hB
    obtain ⟨x,_,hx⟩ := base_tuple M hB
    exact ⟨x,hx,(basisIndicator_ne_zero M F he x).mpr (hx.symm ▸ hB)⟩

/-- Native bases determine the unique possible Krasner tuple coordinates. -/
noncomputable def coordinates : PluckerCoordinates Krasner α M.eRank.toNat :=
  basisIndicator M Krasner (by simp)

@[simp] theorem coordinates_apply (x : Fin M.eRank.toNat → α) :
    coordinates M x = @ite Krasner (M.IsBase (Set.range x)) (Classical.propDecidable _) 1 0 := rfl

@[simp] theorem coordinates_ne_zero (x : Fin M.eRank.toNat → α) :
    coordinates M x ≠ 0 ↔ M.IsBase (Set.range x) := by
  classical
  simp [coordinates_apply]

@[simp] theorem coordinates_isBase (B : Set α) : (coordinates M).IsBase B ↔ M.IsBase B :=
  basisIndicator_isBase M Krasner (by simp) B
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Set Coefficients
variable {α : Type*}

/-- Deleting either occurrence of a repeated label leaves the entire range. -/
theorem range_delete_of_duplicate {n : ℕ} (x : Fin (n+1) → α)
    {i j : Fin (n+1)} (hij : i ≠ j) (hx : x i = x j) :
    Set.range (x ∘ i.succAbove) = Set.range x := by
  ext a
  constructor
  · rintro ⟨k,rfl⟩; exact ⟨i.succAbove k,rfl⟩
  · rintro ⟨k,rfl⟩
    by_cases hki : k = i
    · subst k
      obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hij.symm
      exact ⟨l,by simpa only [Function.comp_apply, hl] using hx.symm⟩
    · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hki
      exact ⟨l,congrArg x hl⟩

theorem krasner_nullFamily_of_second {ι : Type*} [Fintype ι] (f : ι → Krasner)
    (h : ∀ i, f i ≠ 0 → ∃ j, j ≠ i ∧ f j ≠ 0) : NullFamily f := by
  classical
  change nonzeroCount (Finset.univ.val.map f) ≠ 1
  have he : nonzeroCount (Finset.univ.val.map f) =
      (Finset.univ.filter (fun i => f i ≠ 0)).card := by
    simp [nonzeroCount, Multiset.countP_map, Finset.card_def]
  rw [he]
  intro hc
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hfi : f i ≠ 0 := by
    have := Finset.mem_singleton_self i
    rw [← hi] at this
    exact (Finset.mem_filter.mp this).2
  obtain ⟨j,hji,hfj⟩ := h i hfi
  have hj : j ∈ Finset.univ.filter (fun i => f i ≠ 0) := by simp [hfj]
  rw [hi] at hj
  exact hji (Finset.mem_singleton.mp hj)

/-- Native simultaneous exchange proves every Krasner GP relation, including
relations whose outer tuple has repeated labels. -/
theorem strong_of_native_bases {r : ℕ} (p : PluckerCoordinates Krasner α r)
    (M : _root_.Matroid α)
    (hs : ∀ x, p x ≠ 0 ↔ M.IsBase (Set.range x)) : p.Strong := by
  classical
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    apply krasner_nullFamily_of_second
    intro k hk
    have hterms : ∀ j, p.relationTerms x y j ≠ 0 ↔
        p (x ∘ j.succAbove) ≠ 0 ∧ p (Fin.cons (x j) y) ≠ 0 := by
      intro j
      simp [PluckerCoordinates.relationTerms]
    obtain ⟨hB,hC⟩ := (hterms k).mp hk
    by_cases hxi : Function.Injective x
    · have hrB := PluckerCoordinates.range_delete hxi k
      have hn : x k ∉ Set.range y := by
        rintro ⟨i,hi⟩
        have hinj : Function.Injective (Fin.cons (x k) y : Fin (n+1) → α) :=
          p.injective_of_ne_zero hC
        have he := @hinj i.succ 0 (by simpa using hi)
        exact Fin.succ_ne_zero i he
      have hek : x k ∈ Set.range (Fin.cons (x k) y) \ Set.range (x ∘ k.succAbove) := by
        rw [hrB, Fin.range_cons]
        simp
      obtain ⟨f,hf,hB',hC'⟩ := simultaneous_exchange ((hs _).mp hB) ((hs _).mp hC) hek
      have hfB : f ∈ Set.range x \ {x k} := hrB ▸ hf.1
      obtain ⟨j,hj⟩ := hfB.1
      have hjk : j ≠ k := by
        intro h
        subst j
        exact (show f ≠ x k from (hrB ▸ hf.1).2) hj.symm
      refine ⟨j,hjk,(hterms j).mpr ⟨(hs _).mpr ?_,(hs _).mpr ?_⟩⟩
      · have heq : insert (x k) (Set.range (x ∘ k.succAbove)) \ {f} =
            Set.range (x ∘ j.succAbove) := by
          rw [hrB, PluckerCoordinates.range_delete hxi j, hj]
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_range_self k)]
        exact heq ▸ hB'
      · have heq : insert f (Set.range (Fin.cons (x k) y)) \ {x k} =
            Set.range (Fin.cons (x j) y) := by
          rw [Fin.range_cons, Fin.range_cons, hj]
          have hjne : x j ≠ x k := fun h => hjk (hxi h)
          ext a
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          aesop
        exact heq ▸ hC'
    · have hdel := p.injective_of_ne_zero hB
      obtain ⟨i,j,hij,hijx⟩ : ∃ i j, i ≠ j ∧ x i = x j := by
        by_contra h
        apply hxi
        intro i j he
        by_contra hij
        exact h ⟨i,j,hij,he⟩
      have hik : i = k ∨ j = k := by
        by_contra hn
        push Not at hn
        obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hn.1
        obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hn.2
        have hab := hdel (show (x ∘ k.succAbove) a = (x ∘ k.succAbove) b by
          simpa only [Function.comp_apply,ha,hb] using hijx)
        exact hij (by rw [← ha, ← hb, hab])
      obtain ⟨j,hjk,hxjk⟩ : ∃ j, j ≠ k ∧ x j = x k := by
        rcases hik with rfl | rfl
        · exact ⟨j,hij.symm,hijx.symm⟩
        · exact ⟨i,hij,hijx⟩
      refine ⟨j,hjk,(hterms j).mpr ⟨?_,?_⟩⟩
      · apply (hs _).mpr
        rw [range_delete_of_duplicate x hjk hxjk]
        apply (range_delete_of_duplicate x hjk.symm hxjk.symm) ▸ (hs _).mp hB
      · simpa only [hxjk] using hC
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Set Coefficients
variable {α : Type*}

 theorem coordinates_strong (M : _root_.Matroid α) [M.Finite] : (coordinates M).Strong :=
  strong_of_native_bases (coordinates M) M (coordinates_ne_zero M)

/-- The fixed-ground recovery does not require simplicity or positive rank. -/
theorem coordinates_native [Finite α] (M : _root_.Matroid α) [M.Finite]
    (hE : M.E = Set.univ) : (coordinates M).native (coordinates_strong M).weak = M := by
  apply _root_.Matroid.ext_isBase hE.symm
  intro B _
  exact coordinates_isBase M B

 theorem native_rank [Finite α] {r : ℕ} (p : StrongCoefficientMatroid Krasner α r) :
    (StrongCoefficientMatroid.native p).eRank.toNat = r := by
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨x,hx⟩ := p.val.nonzero
    have hB : (p.val.native p.property.weak).IsBase (Set.range x) := ⟨x,rfl,hx⟩
    change (p.val.native p.property.weak).eRank.toNat = r
    rw [← hB.encard_eq_eRank, ← Set.ncard_def]
    exact PluckerCoordinates.IsBase.ncard ⟨x,rfl,hx⟩

/-- On fixed labels in a fixed rank, the native matroid determines the
projective coordinates when one is the only nonzero value. -/
theorem native_injective_of_eq_zero_or_one [Finite α] {r : ℕ}
    {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    (hF : ∀ a : F, a = 0 ∨ a = 1) :
    Function.Injective (StrongCoefficientMatroid.native (F := F) (E := α) (r := r)) := by
  intro p q h
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      apply Quotient.sound
      have he : p.val = q.val := by
        ext x
        have hn : p.val x ≠ 0 ↔ q.val x ≠ 0 := by
          constructor
          · intro hx
            have hb : (p.val.native p.property.weak).IsBase (Set.range x) := ⟨x,rfl,hx⟩
            rw [show p.val.native p.property.weak = q.val.native q.property.weak from h] at hb
            exact (q.val.isBase_range_iff (p.val.injective_of_ne_zero hx)).mp hb
          · intro hx
            have hb : (q.val.native q.property.weak).IsBase (Set.range x) := ⟨x,rfl,hx⟩
            rw [← show p.val.native p.property.weak = q.val.native q.property.weak from h] at hb
            exact (p.val.isBase_range_iff (q.val.injective_of_ne_zero hx)).mp hb
        rcases hF (p.val x) with hp | hp <;>
          rcases hF (q.val x) with hq | hq <;> simp_all
      change p.val.ScalarEquivalent q.val
      rw [he]
      exact PluckerCoordinates.scalarEquivalent_refl q.val

 theorem native_injective [Finite α] {r : ℕ} :
    Function.Injective (StrongCoefficientMatroid.native (F := Krasner) (E := α) (r := r)) :=
  native_injective_of_eq_zero_or_one Krasner.eq_zero_or_one

/-- Full native grounds are used as coordinate types; ambient labels stay outside. -/
noncomputable def ofFiniteMatroid (M : FiniteMatroid α) : LabelledStrongMatroid Krasner α := by
  let := M.property
  let := M.val.ground_finite.to_subtype
  let N := M.val.restrictSubtype M.val.E
  have : N.Finite := ⟨by rw [_root_.Matroid.restrictSubtype_ground]; exact Set.toFinite _⟩
  exact {
    ground := M.val.E
    finite_ground := M.val.ground_finite
    rank := N.eRank.toNat
    coordinates := StrongCoefficientMatroid.mk (coordinates N) (coordinates_strong N) }

@[simp] theorem ofFiniteMatroid_ground (M : FiniteMatroid α) :
    (ofFiniteMatroid M).ground = M.val.E := rfl

@[simp] theorem ofFiniteMatroid_native (M : FiniteMatroid α) :
    (ofFiniteMatroid M).native = M.val := by
  let := M.property
  let := M.val.ground_finite.to_subtype
  change ((coordinates (M.val.restrictSubtype M.val.E)).native
    (coordinates_strong _).weak).mapEmbedding _ = M.val
  rw [coordinates_native _ (_root_.Matroid.restrictSubtype_ground ..)]
  exact M.val.map_val_restrictSubtype_ground_eq

@[simp] theorem ofFiniteMatroid_toFiniteMatroid (M : FiniteMatroid α) :
    (ofFiniteMatroid M).toFiniteMatroid = M := by
  apply Subtype.ext
  exact ofFiniteMatroid_native M
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Coefficients
variable {α : Type*}

/-- Ground, rank and the projective Krasner data are all recovered by native support. -/
theorem labelled_native_injective :
    Function.Injective (LabelledStrongMatroid.native (F := Krasner) (α := α)) := by
  intro P Q h
  have hE : P.ground = Q.ground := by
    rw [← P.native_ground, ← Q.native_ground, h]
  cases P with
  | mk E hfin r p =>
    cases Q with
    | mk D hfin' s q =>
      change E = D at hE
      subst D
      let := hfin.to_subtype
      have hn : StrongCoefficientMatroid.native p = StrongCoefficientMatroid.native q := by
        have hc := congrArg (fun M : _root_.Matroid α => M.comap (Subtype.val : E → α)) h
        change ((StrongCoefficientMatroid.native p).map Subtype.val
          Subtype.val_injective.injOn).comap Subtype.val =
          ((StrongCoefficientMatroid.native q).map Subtype.val
          Subtype.val_injective.injOn).comap Subtype.val at hc
        simpa only [_root_.Matroid.comap_map Subtype.val_injective] using hc
      have hrs : r = s := by rw [← native_rank p, ← native_rank q, hn]
      subst s
      have hpq := native_injective hn
      subst q
      rfl

@[simp] theorem native_ofFiniteMatroid (P : LabelledStrongMatroid Krasner α) :
    ofFiniteMatroid P.toFiniteMatroid = P := by
  apply labelled_native_injective
  exact ofFiniteMatroid_native P.toFiniteMatroid

/-- Krasner coefficient matroids recover every finite labelled native matroid,
including loops, parallel labels and proper ambient ground subsets. -/
noncomputable def labelledEquiv : LabelledStrongMatroid Krasner α ≃ FiniteMatroid α where
  toFun := LabelledStrongMatroid.toFiniteMatroid
  invFun := ofFiniteMatroid
  left_inv := native_ofFiniteMatroid
  right_inv := ofFiniteMatroid_toFiniteMatroid
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Coefficients
variable {α : Type*}

@[simp] theorem recovery_isBase (M : FiniteMatroid α) (B : Set α) :
    (ofFiniteMatroid M).native.IsBase B ↔ M.val.IsBase B := by rw [ofFiniteMatroid_native]

@[simp] theorem recovery_indep (M : FiniteMatroid α) (I : Set α) :
    (ofFiniteMatroid M).native.Indep I ↔ M.val.Indep I := by rw [ofFiniteMatroid_native]

@[simp] theorem recovery_isCircuit (M : FiniteMatroid α) (C : Set α) :
    (ofFiniteMatroid M).native.IsCircuit C ↔ M.val.IsCircuit C := by rw [ofFiniteMatroid_native]

@[simp] theorem recovery_rank (M : FiniteMatroid α) (X : Set α) :
    (ofFiniteMatroid M).native.eRk X = M.val.eRk X := by rw [ofFiniteMatroid_native]

@[simp] theorem recovery_closure (M : FiniteMatroid α) (X : Set α) :
    (ofFiniteMatroid M).native.closure X = M.val.closure X := by rw [ofFiniteMatroid_native]

/-- The existing primitive circuit constructor survives the Krasner round trip. -/
@[simp] theorem circuitPresentation_roundtrip (P : CircuitPresentation α) :
    CircuitPresentation.ofMatroid (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

@[simp] theorem rankPresentation_roundtrip (P : RankPresentation α) :
    RankPresentation.ofMatroid (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

/-- Primitive circuit elimination, not only the circuit-free augmentation adapter,
survives recovery through Krasner coordinates. -/
@[simp] theorem circuitEliminationPresentation_roundtrip (P : CircuitEliminationPresentation α) :
    CircuitEliminationPresentation.ofMatroid
      (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

/-- Primitive submodular rank is recovered with its full labelled rank function. -/
@[simp] theorem submodularRankPresentation_roundtrip (P : SubmodularRankPresentation α) :
    SubmodularRankPresentation.ofMatroid
      (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

@[simp] theorem basisPresentation_roundtrip (P : BasisPresentation α) :
    BasisPresentation.ofMatroid (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

@[simp] theorem independencePresentation_roundtrip (P : IndependencePresentation α) :
    IndependencePresentation.ofMatroid (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp

@[simp] theorem closurePresentation_roundtrip (P : ClosurePresentation α) :
    ClosurePresentation.ofMatroid (ofFiniteMatroid ⟨P.matroid,inferInstance⟩).native = P := by
  simp
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Coefficients
variable {α F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- Erasing coefficients gives exactly the recovered native support, on the same labels. -/
theorem support_eq_recovery (P : LabelledStrongMatroid F α) :
    P.map (Krasner.support F) = ofFiniteMatroid P.toFiniteMatroid := by
  apply labelled_native_injective
  rw [LabelledStrongMatroid.native_map, ofFiniteMatroid_native]
  rfl
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Coefficients
variable {E : Type*} [Finite E] {r : ℕ}

/-- For finite-ground Krasner coordinates the weak hypotheses imply every GP relation. -/
theorem weak_iff_strong (p : PluckerCoordinates Krasner E r) : p.Weak ↔ p.Strong := by
  constructor
  · intro hp
    exact strong_of_native_bases p (p.native hp) (fun x => (p.isBase_range x).symm)
  · exact PluckerCoordinates.Strong.weak

/-- Weak and strong projective Krasner objects agree without changing their representatives. -/
noncomputable def weakStrongEquiv :
    WeakCoefficientMatroid Krasner E r ≃ StrongCoefficientMatroid Krasner E r where
  toFun := Quotient.map (fun p => ⟨p.val, (weak_iff_strong p.val).mp p.property⟩)
    (fun _ _ h => h)
  invFun := Quotient.map (fun p => ⟨p.val, p.property.weak⟩) (fun _ _ h => h)
  left_inv p := by induction p using Quotient.inductionOn; rfl
  right_inv p := by induction p using Quotient.inductionOn; rfl

@[simp] theorem weakStrongEquiv_mk (p : PluckerCoordinates Krasner E r) (hp : p.Weak) :
    weakStrongEquiv (WeakCoefficientMatroid.mk p hp) =
      StrongCoefficientMatroid.mk p ((weak_iff_strong p).mp hp) := rfl

@[simp] theorem weakStrongEquiv_native (p : WeakCoefficientMatroid Krasner E r) :
    StrongCoefficientMatroid.native (weakStrongEquiv p) = WeakCoefficientMatroid.native p := by
  induction p using Quotient.inductionOn
  rfl
end Applications.Matroid.KrasnerRecovery

namespace Applications.Matroid.KrasnerRecovery
open Coefficients
variable {α : Type*}

noncomputable def labelledWeakStrongEquiv :
    LabelledWeakMatroid Krasner α ≃ LabelledStrongMatroid Krasner α where
  toFun P := ⟨P.ground, P.finite_ground, P.rank, weakStrongEquiv P.coordinates⟩
  invFun P := ⟨P.ground, P.finite_ground, P.rank, weakStrongEquiv.symm P.coordinates⟩
  left_inv P := by
    cases P
    simp
  right_inv P := by
    cases P
    simp

@[simp] theorem labelledWeakStrongEquiv_native (P : LabelledWeakMatroid Krasner α) :
    (labelledWeakStrongEquiv P).native = P.native := by
  exact congrArg (fun N : _root_.Matroid P.ground =>
    N.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩) (weakStrongEquiv_native P.coordinates)

/-- The same full labelled recovery holds for weak Krasner matroids. -/
noncomputable def weakLabelledEquiv : LabelledWeakMatroid Krasner α ≃ FiniteMatroid α :=
  labelledWeakStrongEquiv.trans labelledEquiv

@[simp] theorem weakLabelledEquiv_apply (P : LabelledWeakMatroid Krasner α) :
    weakLabelledEquiv P = P.toFiniteMatroid := by
  apply Subtype.ext
  exact labelledWeakStrongEquiv_native P

@[simp] theorem weakLabelledEquiv_symm_native (M : FiniteMatroid α) :
    (weakLabelledEquiv.symm M).native = M.val := by
  have h := weakLabelledEquiv.apply_symm_apply M
  rw [weakLabelledEquiv_apply] at h
  exact congrArg Subtype.val h
end Applications.Matroid.KrasnerRecovery

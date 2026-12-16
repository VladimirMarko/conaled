import Applications.Matroid.FieldDuality

/-! # Coordinate restrictions and the radical of a masked dot product -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Module

/-- Read only the coordinates in S. -/
def readCoordinates {k E : Type*} [Semiring k] (W : Submodule k (E → k)) (S : Set E) : W →ₗ[k] (S → k) :=
  (LinearMap.funLeft k k Subtype.val).comp W.subtype

variable {k E : Type*} [Field k] (W : Submodule k (E → k)) (S : Set E)

theorem finrank_le_ncard_of_read [Finite S] (hi : Injective (readCoordinates W S)) :
    finrank k W ≤ S.ncard := by
  let := Fintype.ofFinite S
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h

theorem bijective_of_read [Finite S] (hs : S.ncard = finrank k W)
    (hi : Injective (readCoordinates W S)) : Bijective (readCoordinates W S) := by
  let := Fintype.ofFinite S
  have := FiniteDimensional.of_injective (readCoordinates W S) hi
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hs]

private theorem basis_minor_iff {r : ℕ} (b : Basis (Fin r) k W) (f : Fin r → E) :
    minor (fun e i ↦ (b i).val e) f ≠ 0 ↔ Injective (readCoordinates W (range f)) := by
  let L := (LinearMap.funLeft k k f).comp W.subtype
  change (Matrix.of fun i j ↦ (b j).val (f i)).det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
  change LinearIndependent k (L ∘ b) ↔ _
  constructor
  · intro hl
    have hd := Submodule.range_ker_disjoint hl
    rw [b.span_eq,disjoint_iff,top_inf_eq,LinearMap.ker_eq_bot] at hd
    exact fun _ _ he ↦ hd (funext fun i ↦ congrFun he ⟨f i,mem_range_self i⟩)
  intro hi
  apply b.linearIndependent.map' L
  rw [LinearMap.ker_eq_bot]
  intro x y he
  apply hi
  funext i
  obtain ⟨_,j,rfl⟩ := i
  exact congrFun he j

/-- The coordinate matroid of a subspace has as bases exactly the
coordinate sets on which restriction is an isomorphism. -/
theorem isBase_ofSubspace_iff [Fintype E] {r : ℕ} (V : RankSubspace k E r) :
    (ofSubspace V).native.IsBase S ↔ Bijective (readCoordinates V.val S) := by
  let b := finBasisOfFinrankEq k V.val V.property
  rw [ofSubspace_eq_basis V b]
  change (∃ f, range f = S ∧ minor (fun e i ↦ (b i).val e) f ≠ 0) ↔ _
  constructor
  · rintro ⟨f,rfl,hf⟩
    have hi := (maximalMinors _ (subspace_basis_minor V.val b)).injective_of_ne_zero hf
    apply bijective_of_read _ _ _ ((basis_minor_iff V.val b f).mp hf)
    rw [ncard_range_of_injective hi,Nat.card_fin,V.property]
  intro hs
  let := Fintype.ofFinite S
  have hd := (LinearEquiv.ofBijective _ hs).finrank_eq
  rw [finrank_pi,V.property] at hd
  let e := (Fintype.equivFinOfCardEq hd.symm).symm
  have he : range (Subtype.val ∘ e) = S := by rw [e.surjective.range_comp,Subtype.range_coe]
  exact ⟨_,he,(basis_minor_iff V.val b _).mpr (by rw [he]; exact hs.1)⟩

/-- A nonzero maximal minor of a basis supplies a set of coordinates
on which restriction is an isomorphism. -/
theorem exists_readCoordinates [Finite E] :
    ∃ S : Set E, S.ncard = finrank k W ∧ Bijective (readCoordinates W S) := by
  let := Fintype.ofFinite E
  let V : RankSubspace k E (finrank k W) := ⟨W,rfl⟩
  obtain ⟨S,hs⟩ := (ofSubspace V).native.exists_isBase
  have hb := (isBase_ofSubspace_iff S V).mp hs
  let := Fintype.ofFinite S
  have hd := (LinearEquiv.ofBijective _ hb).finrank_eq
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hd
  exact ⟨S,hd.symm,hb⟩

variable [Fintype E]
local notation "D" => W.orthogonalBilin (dotProductBilin k k)

/-- Nondegeneracy on W when the pairing ignores the labels in S. -/
def NondegenerateOff : Prop :=
  ∀ x ∈ W, Sᶜ.indicator x ∈ D → x = 0

/-- Radical on the original space, retaining vectors supported entirely
on the ignored coordinates. -/
def maskedRadical : Submodule k (E → k) where
  carrier := {x | x ∈ W ∧ Sᶜ.indicator x ∈ D}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,ha⟩ ⟨hy,hb⟩
    exact ⟨W.add_mem hx hy,by rw [Pi.add_def,indicator_add]; exact Submodule.add_mem _ ha hb⟩
  smul_mem' := by
    rintro c x ⟨hx,ha⟩
    refine ⟨W.smul_mem c hx,?_⟩
    rw [show Sᶜ.indicator (c • x) = c • Sᶜ.indicator x by
      ext i
      by_cases hi : i ∈ S <;> simp [hi]]
    exact Submodule.smul_mem _ c ha

theorem mem_maskedRadical {x : E → k} : x ∈ maskedRadical W S ↔ x ∈ W ∧ Sᶜ.indicator x ∈ D :=
  Iff.rfl

theorem maskedRadical_empty : maskedRadical W ∅ = W ⊓ D := by
  ext
  simp [mem_maskedRadical]

theorem nondegenerateOff_iff_finrank_zero :
    NondegenerateOff W S ↔ finrank k (maskedRadical W S) = 0 := by
  rw [Submodule.finrank_eq_zero,Submodule.eq_bot_iff]
  simp only [mem_maskedRadical,and_imp,NondegenerateOff]

open scoped symmDiff
variable {W S} {T : Set E} {p x : E → k} {f : E}

omit [Fintype E] in
theorem mask_eq_of_zero_on_symmDiff (h : ∀ i ∈ S ∆ T, x i = 0) :
    Sᶜ.indicator x = Tᶜ.indicator x := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht]
  · exact (h i (Or.inl ⟨hs,ht⟩)).symm
  exact h i (Or.inr ⟨ht,hs⟩)

/-- Subtract the two pairings. The only surviving term has sign
determined by whether f was inserted or removed. -/
theorem radical_product_zero (hp : p ∈ maskedRadical W S) (hx : x ∈ maskedRadical W T)
    (hf : f ∈ S ∆ T) (hz : ∀ i ∈ S ∆ T, i ≠ f → p i = 0) : p f * x f = 0 := by
  have h : dotProduct p (Tᶜ.indicator x) - dotProduct x (Sᶜ.indicator p) = 0 :=
    sub_eq_zero.mpr ((show dotProduct p (Tᶜ.indicator x) = 0 from hx.2 p hp.1).trans
      (show dotProduct x (Sᶜ.indicator p) = 0 from hp.2 x hx.1).symm)
  rw [dotProduct,dotProduct,← Finset.sum_sub_distrib,Finset.sum_eq_single f] at h
  · rcases mem_symmDiff.mp hf with ⟨hs,ht⟩|⟨ht,hs⟩ <;> simpa [hs,ht,mul_comm] using h
  · intro i _ hi
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht,mul_comm]
    · simp [hz i (Or.inl ⟨hs,ht⟩) hi]
    simp [hz i (Or.inr ⟨ht,hs⟩) hi]
  simp

theorem injective_read_of_feasible (S : Set E) (h : NondegenerateOff W T) :
    Injective (readCoordinates (maskedRadical W S) (S ∆ T)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply h x.val x.property.1
  rw [← mask_eq_of_zero_on_symmDiff (S := S) (x := x.val) (fun i hi ↦ congrFun hx ⟨i,hi⟩)]
  exact x.property.2

theorem feasible_of_bijective_read
    (h : Bijective (readCoordinates (maskedRadical W S) (S ∆ T))) : NondegenerateOff W T := by
  classical
  intro x hx ho
  have hz (i : E) (hi : i ∈ S ∆ T) : x i = 0 := by
    obtain ⟨y,hy⟩ := h.2 (fun j ↦ if j.val = i then 1 else 0)
    have hyi : y.val i = 1 := by simpa [readCoordinates] using congrFun hy ⟨i,hi⟩
    have he := radical_product_zero y.property (x := x) ⟨hx,ho⟩ hi (fun j hj hji ↦ by
      simpa [hji,readCoordinates] using congrFun hy ⟨j,hj⟩)
    simpa [hyi] using he
  rw [← mask_eq_of_zero_on_symmDiff hz] at ho
  have he : (⟨x,hx,ho⟩ : maskedRadical W S) = 0 := h.1 (funext fun i ↦ hz i i.property)
  exact congrArg Subtype.val he

variable (W S)

theorem injective_of_nondegenerateOff (h : NondegenerateOff W S) :
    Injective (readCoordinates (W ⊓ D) S) := by
  have hi := injective_read_of_feasible ∅ h
  rwa [maskedRadical_empty,show (∅ : Set E) ∆ S = S by ext; grind] at hi

theorem nondegenerateOff_of_bijective (h : Bijective (readCoordinates (W ⊓ D) S)) :
    NondegenerateOff W S := by
  apply feasible_of_bijective_read (S := ∅)
  rwa [maskedRadical_empty,show (∅ : Set E) ∆ S = S by ext; grind]

end Applications.Matroid.FieldPlucker

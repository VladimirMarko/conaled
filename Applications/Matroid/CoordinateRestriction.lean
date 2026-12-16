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

omit [Fintype E] in
private theorem mask_eq_self {x : E → k} (h : ∀ i ∈ S, x i = 0) : Sᶜ.indicator x = x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi,h i]

theorem injective_of_nondegenerateOff (h : NondegenerateOff W S) :
    Injective (readCoordinates (W ⊓ D) S) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply h x.val x.property.1
  rw [mask_eq_self S (x := x.val) (fun i hi ↦ congrFun hx ⟨i,hi⟩)]
  exact x.property.2

/-- Test one ignored coordinate at a time using a vector in the original
radical. Surjectivity allows the other ignored coordinates to be zero. -/
theorem nondegenerateOff_of_bijective (h : Bijective (readCoordinates (W ⊓ D) S)) :
    NondegenerateOff W S := by
  classical
  intro x hx ho
  have hz (i : E) (hi : i ∈ S) : x i = 0 := by
    obtain ⟨y,hy⟩ := h.2 (fun j ↦ if j.val = i then 1 else 0)
    have ha : dotProduct y.val x = 0 := by
      rw [dotProduct_comm]
      exact y.property.2 x hx
    have hb : dotProduct y.val (Sᶜ.indicator x) = 0 := ho y.val y.property.1
    have he : dotProduct y.val (x - Sᶜ.indicator x) = 0 := by rw [dotProduct_sub,ha,hb,sub_zero]
    rw [dotProduct,Finset.sum_eq_single i] at he
    · have hyi : y.val i = 1 := by simpa [readCoordinates] using congrFun hy ⟨i,hi⟩
      simpa [hyi,hi] using he
    · intro j _ hji
      by_cases hj : j ∈ S
      · have hyj : y.val j = 0 := by simpa [hji,readCoordinates] using congrFun hy ⟨j,hj⟩
        rw [hyj,zero_mul]
      simp [hj]
    simp
  rw [mask_eq_self S hz] at ho
  have he : (⟨x,hx,ho⟩ : ↥(W ⊓ D)) = 0 := h.1 (funext fun i ↦ hz i i.property)
  exact congrArg Subtype.val he

end Applications.Matroid.FieldPlucker

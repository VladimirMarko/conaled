import Applications.Matroid.CountingIntersections
import Applications.Matroid.WeakFieldRecovery

/-! # Binary realizations from circuit–cocircuit parity -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Binary
open Coefficients FieldPlucker KrasnerRecovery
variable {E : Type*} {r : ℕ}

theorem eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem null_iff_even (s : Multiset (ZMod 2)) : IsNull s ↔ Even (nonzeroCount s) := by
  have h : s.sum = (nonzeroCount s : ZMod 2) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rcases eq_zero_or_one a with rfl | rfl <;> simp [nonzeroCount_cons,ih,add_comm]
  rw [ring_null_iff,h,ZMod.natCast_eq_zero_iff_even]

/-- Parity of intersection sizes for finite matroids. As usual with
`Set.ncard`, infinite intersections would count as zero. -/
def EvenIntersections (M : _root_.Matroid E) : Prop :=
  ∀ C K, M.IsCircuit C → M.IsCocircuit K → Even (C ∩ K).ncard

theorem strong_iff_even {M : _root_.Matroid E} {p : PluckerCoordinates (ZMod 2) E r}
    (hs : ∀ B, M.IsBase B ↔ p.IsBase B) :
    p.Strong ↔ EvenIntersections M :=
  PluckerCoordinates.strong_iff_intersections_of_count hs Even null_iff_even

variable (M : _root_.Matroid E)

/-- Only the support is used here. Parity supplies the relations. -/
def coordinates [M.Finite] : PluckerCoordinates (ZMod 2) E M.eRank.toNat :=
  basisIndicator M (ZMod 2) (by rw [field_epsilon]; decide)

theorem coordinates_isBase [M.Finite] (B : Set E) :
    (coordinates M).IsBase B ↔ M.IsBase B :=
  basisIndicator_isBase M _ _ B

theorem coordinates_strong_iff [M.Finite] : (coordinates M).Strong ↔ EvenIntersections M :=
  strong_iff_even fun B ↦ (coordinates_isBase M B).symm

section
variable [Finite E]

theorem native_even (P : StrongCoefficientMatroid (ZMod 2) E r) :
    EvenIntersections P.native := by
  induction P using Quotient.inductionOn with
  | _ p => exact (strong_iff_even (p.val.native_isBase p.property.weak)).mp p.property

theorem exists_strong_iff (hE : M.E = Set.univ) :
    (∃ P : StrongCoefficientMatroid (ZMod 2) E M.eRank.toNat, P.native = M) ↔
      EvenIntersections M := by
  constructor
  · rintro ⟨P,h⟩
    rw [← h]
    exact native_even P
  intro h
  refine ⟨StrongCoefficientMatroid.mk (coordinates M) ((coordinates_strong_iff M).mpr h),?_⟩
  apply _root_.Matroid.ext_isBase hE.symm
  intro B _
  exact coordinates_isBase M B

theorem exists_weak_iff (hE : M.E = Set.univ) :
    (∃ P : WeakCoefficientMatroid (ZMod 2) E M.eRank.toNat, P.native = M) ↔
      EvenIntersections M := by
  rw [← exists_strong_iff M hE]
  constructor
  · rintro ⟨P,h⟩
    exact ⟨weakStrongEquiv P,by rwa [native_weakStrongEquiv]⟩
  rintro ⟨P,h⟩
  exact ⟨P.toWeak,by rwa [StrongCoefficientMatroid.native_toWeak]⟩

end

variable [Fintype E]

theorem exists_subspace_iff (hE : M.E = Set.univ) :
    (∃ W : RankSubspace (ZMod 2) E M.eRank.toNat, (ofSubspace W).native = M) ↔
      EvenIntersections M := by
  rw [← exists_strong_iff M hE]
  constructor
  · rintro ⟨W,h⟩
    exact ⟨ofSubspace W,h⟩
  rintro ⟨P,h⟩
  exact ⟨toSubspace P,by rwa [ofSubspace_toSubspace]⟩

theorem subspace_injective :
    Function.Injective (fun W : RankSubspace (ZMod 2) E r ↦ (ofSubspace W).native) := by
  intro W V h
  have he : ofSubspace W = ofSubspace V := native_injective_of_eq_zero_or_one eq_zero_or_one h
  rw [← toSubspace_ofSubspace W,he,toSubspace_ofSubspace]

/-- The representing subspace on the given labels is unique. Its row
basis, hence a representing matrix, need not be unique. -/
theorem unique_subspace_iff (hE : M.E = Set.univ) :
    (∃! W : RankSubspace (ZMod 2) E M.eRank.toNat, (ofSubspace W).native = M) ↔
      EvenIntersections M := by
  rw [← exists_subspace_iff M hE]
  refine ⟨ExistsUnique.exists,?_⟩
  rintro ⟨W,h⟩
  exact ⟨W,h,fun V hv ↦ subspace_injective (hv.trans h.symm)⟩

end Applications.Matroid.Binary

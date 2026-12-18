import Applications.Matroid.CodeState

/-! # The nonempty continuation classes of a cut form disjoint rectangles -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set
open scoped Classical

/-- Rows or columns outside all blocks are allowed. -/
structure Blocks {X Y : Type*} (R : X → Y → Prop) (n : ℕ) where
  left : Fin n → Set X
  right : Fin n → Set Y
  rows : ∀ i, (left i).Nonempty
  cols : ∀ i, (right i).Nonempty
  row_unique : ∀ {i j x}, x ∈ left i → x ∈ left j → i = j
  col_unique : ∀ {i j y}, y ∈ right i → y ∈ right j → i = j
  covers : ∀ x y, R x y ↔ ∃ i, x ∈ left i ∧ y ∈ right i

namespace Blocks
variable {X Y : Type*} {R : X → Y → Prop} {n : ℕ} (B : Blocks R n)
def row (i) := (B.rows i).choose
def col (i) := (B.cols i).choose

theorem diagonal (i j) : R (B.row i) (B.col j) ↔ i = j := by
  rw [B.covers]
  constructor
  · rintro ⟨l,h,g⟩
    exact (B.row_unique (B.rows i).choose_spec h).trans (B.col_unique g (B.cols j).choose_spec)
  rintro rfl
  exact ⟨i,(B.rows i).choose_spec,(B.cols i).choose_spec⟩

theorem row_injective : Function.Injective B.row :=
  fun i j h => B.row_unique (B.rows i).choose_spec (show B.row i ∈ B.left j by
    rw [h]; exact (B.rows j).choose_spec)

theorem col_injective : Function.Injective B.col :=
  fun i j h => B.col_unique (B.cols i).choose_spec (show B.col i ∈ B.right j by
    rw [h]; exact (B.cols j).choose_spec)

end Blocks

variable {E k : Type*} [Field k] (C : Submodule k (E → k)) (S : Set E)

def compatible (x : S → k) (y : ↥(Sᶜ) → k) := y ∈ continuations C S x

theorem compatible_splice (a b : C) :
    compatible C S (a.val ∘ Subtype.val) (b.val ∘ Subtype.val) ↔
      codeState C S a = codeState C S b := by
  rw [codeState_eq_iff]
  change extendWord S _ + extendWord Sᶜ _ ∈ C ↔ _
  rw [spliceWord,show ((a.val - b.val) ∘ (@Subtype.val E (· ∈ S))) =
      (a.val ∘ Subtype.val) - (b.val ∘ Subtype.val) from rfl,map_sub]
  have he := (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (split_word S b.val))).symm
  rw [sub_add_eq_add_sub,add_sub_assoc,he]

theorem compatible_iff (x : S → k) (y : ↥(Sᶜ) → k) :
    compatible C S x y ↔ ∃ c : C, c.val ∘ Subtype.val = x ∧ c.val ∘ Subtype.val = y := by
  constructor
  · intro h
    refine ⟨⟨extendWord S x + extendWord Sᶜ y,h⟩,funext fun i => ?_,funext fun i => ?_⟩
    · simp [extendWord_zero Sᶜ y (not_not.mpr i.property)]
    simp [extendWord_zero S x i.property]
  rintro ⟨c,rfl,rfl⟩
  exact (compatible_splice C S c c).mpr rfl

variable [Finite E] [Finite k]

def continuationBlocks : Blocks (compatible C S) (Nat.card (CodeState C S)) := by
  let := Finite.of_surjective _ (codeState_surjective C S)
  let e := Finite.equivFin (CodeState C S)
  let f (a : C) := e (codeState C S a)
  have surj : Function.Surjective f := e.surjective.comp (codeState_surjective C S)
  refine {
    left := fun i => {x | ∃ a : C, f a = i ∧ a.val ∘ Subtype.val = x}
    right := fun i => {y | ∃ a : C, f a = i ∧ a.val ∘ Subtype.val = y}
    rows := fun i => by obtain ⟨a,h⟩ := surj i; exact ⟨_,a,h,rfl⟩
    cols := fun i => by obtain ⟨a,h⟩ := surj i; exact ⟨_,a,h,rfl⟩
    row_unique := ?_
    col_unique := ?_
    covers := ?_ }
  · rintro i j x ⟨a,rfl,rfl⟩ ⟨b,rfl,h⟩
    apply congrArg e
    apply (compatible_splice C S a b).mp
    rw [← h]
    exact (compatible_splice C S b b).mpr rfl
  · rintro i j y ⟨a,rfl,rfl⟩ ⟨b,rfl,h⟩
    apply congrArg e
    apply (compatible_splice C S a b).mp
    rw [h]
    exact (compatible_splice C S a a).mpr rfl
  intro x y
  constructor
  · intro h
    obtain ⟨c,rfl,rfl⟩ := (compatible_iff C S x y).mp h
    exact ⟨f c,⟨c,rfl,rfl⟩,⟨c,rfl,rfl⟩⟩
  rintro ⟨i,⟨a,rfl,rfl⟩,⟨b,h,rfl⟩⟩
  exact (compatible_splice C S a b).mpr (e.injective h.symm)

end Applications.Matroid.FieldPlucker

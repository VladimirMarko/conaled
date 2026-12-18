import Applications.Matroid.CodeState
import Mathlib.InformationTheory.Hamming
import Mathlib.Basic.Real.Basic

/-! # Factorization rank of a Hamming distance matrix

The factorization part of Karthik Sheshadri, arXiv:2607.23471v1, Theorem 1.
We use code-state fibres for the upper bound and incompatible splices
for the lower bound. Neither nonnegative factors nor a trellis are assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open scoped Classical

/-- Pointwise minimum, expressed by lower bounds and attainment. -/
def HasTerms {X Y : Type*} (D : X → Y → ℕ) (m : ℕ) :=
  ∃ (L : Fin m → X → WithTop ℝ) (R : Fin m → Y → WithTop ℝ),
    ∀ x y, IsLeast (Set.range fun j => L j x + R j y) (D x y : WithTop ℝ)

/-- Use on matrices admitting a finite factorization. -/
def factorRank {X Y : Type*} (D : X → Y → ℕ) := sInf {m | HasTerms D m}

namespace CutDistance
variable {E k : Type*} [Fintype E] [Field k] [DecidableEq k]
  (C : Submodule k (E → k)) (S : Set E)

def half (A : Set E) (x : A → k) (c : C) := hammingDist x (c.val ∘ Subtype.val)

/-- Hamming distance to the code, counting disagreements separately
on the two disjoint parts of the received word. -/
def matrix (x : S → k) (y : ↥(Sᶜ) → k) :=
  sInf (Set.range fun c : C => half C S x c + half C Sᶜ y c)

private theorem half_zero (A : Set E) (x : A → k) (c : C) :
    half C A x c = 0 ↔ x = c.val ∘ Subtype.val := hammingDist_eq_zero

private theorem attained (x : S → k) (y : ↥(Sᶜ) → k) :
    ∃ c : C, half C S x c + half C Sᶜ y c = matrix C S x y :=
  Nat.sInf_mem (Set.range_nonempty _)

private def costs (s : CodeState C S) (A : Set E) (x : A → k) :=
  half C A x '' {c | codeState C S c = s}

private theorem winner (s : CodeState C S) (A : Set E) (x : A → k) :
    ∃ c : C, codeState C S c = s ∧ half C A x c = sInf (costs C S s A x) := by
  obtain ⟨c,hc⟩ := codeState_surjective C S s
  exact Nat.sInf_mem (s := costs C S s A x) ⟨_,c,hc,rfl⟩

private theorem bound (s : CodeState C S) (x : S → k) (y : ↥(Sᶜ) → k) :
    matrix C S x y ≤ sInf (costs C S s S x) + sInf (costs C S s Sᶜ y) := by
  obtain ⟨a,ha,ea⟩ := winner C S s S x
  obtain ⟨b,hb,eb⟩ := winner C S s Sᶜ y
  let c : C := ⟨_,(codeState_eq_iff C S a b).mp (ha.trans hb.symm)⟩
  have hl : c.val ∘ (@Subtype.val E (· ∈ S)) = a.val ∘ Subtype.val :=
    funext fun i => spliceWord_of_mem S _ _ i.property
  have hr : c.val ∘ (@Subtype.val E (· ∈ Sᶜ)) = b.val ∘ Subtype.val :=
    funext fun i => spliceWord_of_notMem S _ _ i.property
  apply Nat.sInf_le
  exact ⟨c,by simp only [half,hl,hr]; exact congrArg₂ (· + ·) ea eb⟩

variable [Finite k]

theorem upper : HasTerms (matrix C S) (Nat.card (CodeState C S)) := by
  let := Finite.of_surjective _ (codeState_surjective C S)
  let e := (Finite.equivFin (CodeState C S)).symm
  refine ⟨fun j x => ↑(sInf (costs C S (e j) S x)),
    fun j y => ↑(sInf (costs C S (e j) Sᶜ y)),fun x y => ⟨?_,?_⟩⟩
  · obtain ⟨c,hc⟩ := attained C S x y
    obtain ⟨j,hj⟩ := e.surjective (codeState C S c)
    refine ⟨j,?_⟩
    simp only [← Nat.cast_add]
    apply congrArg Nat.cast
    exact le_antisymm ((Nat.add_le_add (Nat.sInf_le (s := costs C S (e j) S x) ⟨c,hj.symm,rfl⟩)
      (Nat.sInf_le (s := costs C S (e j) Sᶜ y) ⟨c,hj.symm,rfl⟩)).trans_eq hc) (bound C S _ x y)
  · rintro _ ⟨j,rfl⟩
    simp only [← Nat.cast_add]
    exact Nat.cast_le.mpr (bound C S _ x y)

omit [Finite k] in
private theorem zero_iff (a b : C) :
    matrix C S (a.val ∘ Subtype.val) (b.val ∘ Subtype.val) = 0 ↔
      codeState C S a = codeState C S b := by
  rw [codeState_eq_iff]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := attained C S (a.val ∘ Subtype.val) (b.val ∘ Subtype.val)
    have ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp (hc.trans h)
    suffices spliceWord S a.val b.val = c.val by rw [this]; exact c.property
    funext i
    by_cases hi : i ∈ S
    · rw [spliceWord_of_mem _ _ _ hi]
      exact congrFun ((half_zero C _ _ _).mp hl) ⟨i,hi⟩
    rw [spliceWord_of_notMem _ _ _ hi]
    exact congrFun ((half_zero C _ _ _).mp hr) ⟨i,hi⟩
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    refine ⟨⟨_,h⟩,Nat.add_eq_zero_iff.mpr ⟨(half_zero C _ _ _).mpr ?_,
      (half_zero C _ _ _).mpr ?_⟩⟩
    · exact funext fun i => (spliceWord_of_mem S _ _ i.property).symm
    exact funext fun i => (spliceWord_of_notMem S _ _ i.property).symm

omit [Finite k] in
theorem lower {m : ℕ} (h : HasTerms (matrix C S) m) :
    Nat.card (CodeState C S) ≤ m := by
  obtain ⟨L,R,h⟩ := h
  choose c hc using codeState_surjective C S
  let x := fun s => (c s).val ∘ (@Subtype.val E (· ∈ S))
  let y := fun s => (c s).val ∘ (@Subtype.val E (· ∈ Sᶜ))
  have tight (s) : ∃ j, L j (x s) + R j (y s) = 0 := by
    have a := (h (x s) (y s)).1
    rw [show matrix C S (x s) (y s) = 0 from (zero_iff C S _ _).mpr rfl,Nat.cast_zero] at a
    exact a
  choose j hj using tight
  rw [← Nat.card_fin m]
  apply Nat.card_le_card_of_injective j
  intro s t he
  have ht := hj t
  rw [← he] at ht
  have cross := add_le_add ((h (x s) (y t)).2 ⟨j s,rfl⟩) ((h (x t) (y s)).2 ⟨j s,rfl⟩)
  have eq : L (j s) (x s) + R (j s) (y t) + (L (j s) (x t) + R (j s) (y s)) = 0 := by
    calc
      _ = L (j s) (x s) + R (j s) (y s) + (L (j s) (x t) + R (j s) (y t)) := by ac_rfl
      _ = 0 := by rw [hj,ht,add_zero]
  rw [eq,← Nat.cast_add,← Nat.cast_zero (R := WithTop ℝ),Nat.cast_le] at cross
  exact (hc s).symm.trans (((zero_iff C S _ _).mp (by change matrix C S (x s) (y t) = 0; omega)).trans (hc t))

theorem rank_eq : factorRank (matrix C S) = Nat.card (CodeState C S) :=
  le_antisymm (Nat.sInf_le (upper C S)) (lower C S (Nat.sInf_mem (s := {m | HasTerms (matrix C S) m}) ⟨_,upper C S⟩))

end CutDistance
end Applications.Matroid.FieldPlucker

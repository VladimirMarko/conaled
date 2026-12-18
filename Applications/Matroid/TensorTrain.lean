import Applications.Matroid.MembershipRanks
import Applications.Matroid.CodeTrellis
import Applications.Matroid.SyndromeDecoder

/-! # Contraction and unfolding of a one-bit tensor train

Oseledets (2011), Eq. (2.1) and Theorem 2.1. The lower bound permits
arbitrary finite boundary spaces with initial and final vectors. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open SyndromeDecoder
open scoped Classical
universe u
structure TensorTrain (F : Type*) (n : ℕ) where
  Bond : Fin (n+1) → Type u
  [finite : ∀ i, Fintype (Bond i)]
  initial : Bond 0 → F
  core : ∀ j : Fin n, Bit → Bond j.castSucc → Bond j.succ → F
  final : Bond (Fin.last n) → F

attribute [instance] TensorTrain.finite

namespace TensorTrain
section
variable {F E : Type*} [Semiring F] {n : ℕ} (T : TensorTrain F n) (e : Fin n ≃ E)
  (x : E → Bit)

/-- Contract the cores strictly before a cut. -/
def left (i : Fin (n+1)) : T.Bond i → F :=
  Fin.induction (motive := fun j => T.Bond j → F) T.initial
    (fun j h t => ∑ s, h s * T.core j (x (e j)) s t) i

def right (i : Fin (n+1)) : T.Bond i → F :=
  Fin.reverseInduction (motive := fun j => T.Bond j → F) T.final
    (fun j h s => ∑ t, T.core j (x (e j)) s t * h t) i

def contract : F := ∑ s, T.left e x (Fin.last n) s * T.final s

theorem left_succ (j : Fin n) (t) : T.left e x j.succ t =
    ∑ s, T.left e x j.castSucc s * T.core j (x (e j)) s t := by simp [left]

theorem right_castSucc (j : Fin n) (s) : T.right e x j.castSucc s =
    ∑ t, T.core j (x (e j)) s t * T.right e x j.succ t := by simp [right]

theorem cut (i : Fin (n+1)) :
    T.contract e x = ∑ s, T.left e x i s * T.right e x i s := by
  induction i using Fin.reverseInduction with
  | last => simp [contract,right]
  | cast j ih =>
    rw [ih]
    simp only [left_succ,right_castSucc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem left_eq (y : E → Bit) (i : Fin (n+1)) (h : Set.EqOn x y (beforeCut e i)) :
    T.left e x i = T.left e y i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := ih (fun a ha => h (show a ∈ beforeCut e j.succ from Nat.lt_succ_of_lt ha))
    funext t
    rw [left_succ,left_succ,he,h (show e j ∈ beforeCut e j.succ by simp [beforeCut])]

theorem right_eq (y : E → Bit) (i : Fin (n+1)) (h : Set.EqOn x y (beforeCut e i)ᶜ) :
    T.right e x i = T.right e y i := by
  induction i using Fin.reverseInduction with
  | last => simp [right]
  | cast j ih =>
    have he := ih (fun _ ha => h (fun hb => ha (Nat.lt_succ_of_lt hb)))
    funext s
    rw [right_castSucc,right_castSucc,he,h (show e j ∈ (beforeCut e j.castSucc)ᶜ by simp [beforeCut])]

end

variable {F E : Type*} [Field F] {n : ℕ} (T : TensorTrain F n) (e : Fin n ≃ E)

theorem flatten_bound [Fintype E] (i : Fin (n+1)) :
    (flatten (beforeCut e i) (T.contract e)).rank ≤ Nat.card (T.Bond i) := by
  let S := beforeCut e i
  let A := Matrix.of fun (u : S → Bit) s => T.left e (extendWord S u) i s
  let B := Matrix.of fun s (v : ↥(Sᶜ) → Bit) => T.right e (extendWord Sᶜ v) i s
  have he : flatten S (T.contract e) = A * B := by
    ext u v
    have hl : Set.EqOn (extendWord S u + extendWord Sᶜ v) (extendWord S u) S :=
      fun _ ha => by rw [Pi.add_apply,extendWord_zero Sᶜ _ (not_not.mpr ha),add_zero]
    have hr : Set.EqOn (extendWord S u + extendWord Sᶜ v) (extendWord Sᶜ v) Sᶜ :=
      fun _ ha => by rw [Pi.add_apply,extendWord_zero S _ ha,zero_add]
    rw [flatten,Matrix.of_apply,cut _ _ _ i,T.left_eq _ _ _ i hl,T.right_eq _ _ _ i hr]
    rfl
  rw [he,Nat.card_eq_fintype_card]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem code_bound [Fintype E] (C : Submodule Bit (E → Bit))
    (h : T.contract e = codeTensor C F) (i : Fin (n+1)) :
    Nat.card (CodeState C (beforeCut e i)) ≤ Nat.card (T.Bond i) := by
  have ht := T.flatten_bound e i
  rwa [h,flatten_rank] at ht

end TensorTrain
end Applications.Matroid.FieldPlucker

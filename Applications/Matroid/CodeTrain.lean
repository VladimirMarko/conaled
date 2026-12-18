import Applications.Matroid.TensorTrain
import Applications.Matroid.CodeMachine

/-! # Derivative transition cores attain all the unfolding ranks at once -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeLanguage
open LanguageDerivatives SyndromeDecoder
open scoped Classical
variable {E : Type} [Fintype E] {n : ℕ} (e : Fin n ≃ E) (C : Submodule Bit (E → Bit))
section
variable (F : Type*) [Semiring F]

/-- A missing live derivative gives an all-zero row. Both boundary
spaces have dimension one, even for an order of length zero. -/
abbrev train : TensorTrain.{0} F n where
  Bond := Layer e C
  finite i := by have := finite_layer e C i; exact Fintype.ofFinite _
  initial _ := 1
  core j b s t := if residual b (live e C j.castSucc s) = live e C j.succ t then 1 else 0
  final _ := 1

theorem train_left (x : E → Bit) (i : Fin (n+1)) (t : Layer e C i) :
    (train e C F).left e x i t =
      if after e C (pre e i x) = live e C i t then 1 else 0 := by
  induction i using Fin.induction with
  | zero =>
    have he : after e C (pre e 0 x) = live e C 0 t := by simp [live,pre]
    rw [ite_eq_left he]
    rfl
  | succ j ih =>
    rw [TensorTrain.left_succ,pre_succ,after,residualWord_append]
    let L := after e C (pre e j.castSucc x)
    change _ = if residual (x (e j)) L = live e C j.succ t then 1 else 0
    rcases layer_cases e C j.castSucc (pre e j.castSucc x) (length_pre _ _ _) with h|⟨s,h⟩
    · have hz : residual (x (e j)) L = 0 := by rw [show L = 0 from h]; rfl
      rw [hz,ite_eq_right (live_ne_zero e C _ t).symm]
      exact Finset.sum_eq_zero fun u _ => by
        rw [ih u,h,ite_eq_right (live_ne_zero e C _ u).symm,zero_mul]
    rw [Finset.sum_eq_single s]
    · rw [ih s,ite_eq_left h.symm,one_mul,show L = live e C j.castSucc s from h.symm]
    · intro u _ hu
      have hn : L ≠ live e C j.castSucc u := fun he =>
        hu (live_injective e C _ (he.symm.trans h.symm))
      rw [ih u,ite_eq_right hn,zero_mul]
    simp

theorem train_contract : (train e C F).contract e = codeTensor C F := by
  funext x
  let i := Fin.last n
  let s : Layer e C i := 0
  have hs : Subsingleton (Layer e C i) := CodeTrellis.endpoints e C i (.inr rfl)
  have h : after e C (pre e i x) = live e C i s ↔ x ∈ C := by
    constructor
    · intro he
      have hw := live_witness e C i s
      rw [← he] at hw
      change pre e i x ++ post e i (representative e C i s).val ∈ language e C at hw
      rw [pre,post,List.take_of_length_le (by simp [i]),List.drop_eq_nil_of_le (by simp [i]),
        List.append_nil,mem_language] at hw
      exact hw
    intro hx
    rw [hs.elim s (codeState C _ ⟨x,hx⟩),live_state]
  rw [TensorTrain.contract,Finset.sum_eq_single s]
  · rw [train_left]
    change (if after e C (pre e i x) = live e C i s then 1 else 0) * (1 : F) = _
    simp [codeTensor,h]
  · exact fun t _ ht => (ht (hs.elim _ _)).elim
  simp

end

variable (F : Type*) [Field F]

theorem simultaneous (T : TensorTrain F n) (h : T.contract e = codeTensor C F) (i) :
    Nat.card ((train e C F).Bond i) ≤ Nat.card (T.Bond i) :=
  T.code_bound e C h i

end Applications.Matroid.FieldPlucker.CodeLanguage

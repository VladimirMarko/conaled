import Applications.Matroid.GramContraction

/-! # A symmetric block for the masked radical of the dependency space -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function
open scoped _root_.Matroid
variable {k E : Type*} [Field k] [DecidableEq E] {r n : ℕ}
  (p : E ≃ Fin n) (v : E → Fin r → k) (S : Set E) [DecidablePred (· ∈ S)]

namespace DependencyBlock
/-- Store the row coefficients first and the labelled coordinates second. -/
def index : Fin r ⊕ E ≃ Fin (r+n) :=
  ((Equiv.refl _).sumCongr p).trans finSumFinEquiv

def pack (y : Fin r → k) (x : E → k) : Fin (r+n) → k :=
  Sum.elim y x ∘ (index p).symm

/-- Join the rows [0 A] and [Aᵀ P] with P the diagonal projection off S. -/
def block : Fin r ⊕ E → Fin (r+n) → k :=
  Sum.elim (fun i ↦ pack p 0 (fun e ↦ v e i))
    (fun e ↦ pack p (v e) (if e ∈ S then 0 else Pi.single e 1))

theorem block_symmetric (i j : Fin r ⊕ E) :
    block p v S i (index p j) = block p v S j (index p i) := by
  cases i <;> cases j <;> simp [block,pack]
  rename_i e f
  by_cases h : e = f
  · subst f; rfl
  split_ifs <;> simp [h,Ne.symm h]

/-- Adjoin the labelled unit columns. -/
def augment : (Fin r ⊕ E) ⊕ E → Fin (r+n) → k :=
  Sum.elim (block p v S) (fun e ↦ pack p 0 (Pi.single e 1))

variable [Fintype E]
local notation "idx" => (index (r := r) p)

omit [DecidableEq E] in
theorem dot_pack (c : Fin (r+n) → k) (y : Fin r → k) (x : E → k) :
    c ⬝ᵥ pack p y x =
      (fun i ↦ c (idx (.inl i))) ⬝ᵥ y + (fun e ↦ c (idx (.inr e))) ⬝ᵥ x := by
  unfold dotProduct
  rw [← Equiv.sum_comp idx,Fintype.sum_sum_type]
  simp [pack]

theorem dot_unit (c : Fin (r+n) → k) (e : E) :
    c ⬝ᵥ augment p v S (.inr e) = c (idx (.inr e)) := by
  simp [augment,dot_pack]

theorem dot_right (c : Fin (r+n) → k) (e : E) :
    c ⬝ᵥ block p v S (.inr e) =
      (fun i ↦ c (idx (.inl i))) ⬝ᵥ v e + Sᶜ.indicator (fun j ↦ c (idx (.inr j))) e := by
  by_cases he : e ∈ S <;> simp [block,dot_pack,he]

omit [Fintype E] [DecidableEq E] in
theorem row_eq_zero (hv : ∃ x, minor v x ≠ 0) (y : Fin r → k)
    (h : ∀ e, y ⬝ᵥ v e = 0) : y = 0 := by
  apply funext
  apply Fintype.linearIndependent_iff.mp (row_independent v hv) y
  funext e
  simpa only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h e

/-- The extra columns determine x, and full row rank then determines y. -/
theorem full (hv : ∃ x, minor v x ≠ 0) : ∃ b, minor (augment p v S) b ≠ 0 := by
  apply exists_minor_of_row_independent
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz (a) : c ⬝ᵥ augment p v S a = 0 := by
    simpa only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc a
  have hx : (fun e ↦ c (idx (.inr e))) = 0 :=
    funext fun e ↦ (dot_unit p v S c e).symm.trans (hz (.inr e))
  have hy := row_eq_zero v hv (fun i ↦ c (idx (.inl i))) (fun e ↦ by
    have h : c ⬝ᵥ block p v S (.inr e) = 0 := hz (.inl (.inr e))
    simpa only [dot_right,hx,indicator_zero',Pi.zero_apply,add_zero] using h)
  intro i
  obtain ⟨i,rfl⟩ := (idx).surjective i
  cases i with
  | inl i => exact congrFun hy i
  | inr e => exact congrFun hx e

theorem kernel_iff (y : Fin r → k) (x : E → k) :
    (∀ i, pack p y x ⬝ᵥ block p v S i = 0) ↔
      x ∈ dependencySpace v ∧ ∀ e, y ⬝ᵥ v e = -(Sᶜ.indicator x e) := by
  rw [Sum.forall,mem_dependencySpace]
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨fun i ↦ ?_,fun e ↦ ?_⟩
    · have h := hl i
      simp only [block,Sum.elim_inl,dot_pack] at h
      simpa [pack,dotProduct,mul_comm] using h
    rw [← add_eq_zero_iff_eq_neg]
    simpa only [dot_right,pack,comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Sum.elim_inl] using hr e
  rintro ⟨hl,hr⟩
  constructor
  · intro i
    simp only [block,Sum.elim_inl,dot_pack]
    simpa [pack,dotProduct,mul_comm] using hl i
  intro e
  rw [dot_right]
  simp [pack,hr]

omit [DecidableEq E] [DecidablePred (· ∈ S)] in
private theorem radical_iff (x : E → k) :
    x ∈ maskedRadical (dependencySpace v) S ↔
      x ∈ dependencySpace v ∧ -(Sᶜ.indicator x) ∈ rowSpace v := by
  have hd : (dependencySpace v).orthogonalBilin (dotProductBilin k k) = rowSpace v := by
    rw [← rowSpace_orthogonal]
    exact RankSubspace.dual_dual_val (⟨rowSpace v,rfl⟩ :
      RankSubspace k E (Module.finrank k (rowSpace v)))
  change x ∈ dependencySpace v ∧ Sᶜ.indicator x ∈
    (dependencySpace v).orthogonalBilin (dotProductBilin k k) ↔ _
  rw [hd,Submodule.neg_mem_iff]

/-- Project a kernel pair onto its labelled coordinates. -/
theorem exists_lift (x : E → k) :
    x ∈ maskedRadical (dependencySpace v) S ↔
      ∃ y, ∀ i, pack p y x ⬝ᵥ block p v S i = 0 := by
  simp_rw [kernel_iff,radical_iff,mem_rowSpace_iff_linear]
  constructor
  · rintro ⟨hx,L,hL⟩
    obtain ⟨y,rfl⟩ := (dotProductEquiv k (Fin r)).surjective L
    exact ⟨y,hx,hL⟩
  rintro ⟨y,hx,hy⟩
  exact ⟨hx,dotProductBilin k k y,hy⟩

theorem unique_lift (hv : ∃ b, minor v b ≠ 0) (x : E → k) :
    x ∈ maskedRadical (dependencySpace v) S ↔
      ∃! y, ∀ i, pack p y x ⬝ᵥ block p v S i = 0 := by
  rw [exists_lift p]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨y,hy⟩
  refine ⟨y,hy,fun z hz ↦ sub_eq_zero.mp (row_eq_zero v hv _ fun e ↦ ?_)⟩
  rw [sub_dotProduct,((kernel_iff p v S z x).mp hz).2 e,
    ((kernel_iff p v S y x).mp hy).2 e,sub_self]

theorem rows (x : E → k) :
    x ∈ maskedRadical (dependencySpace v) S ↔ ∃ L : (Fin (r+n) → k) →ₗ[k] k,
      (∀ i, L (augment p v S (.inl i)) = 0) ∧ ∀ e, L (augment p v S (.inr e)) = x e := by
  rw [exists_lift p]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨dotProductBilin k k (pack p y x),hy,fun e ↦ ?_⟩
    change pack p y x ⬝ᵥ augment p v S (.inr e) = x e
    rw [dot_unit]
    simp [pack]
  rintro ⟨L,hi,he⟩
  obtain ⟨c,rfl⟩ := (dotProductEquiv k (Fin (r+n))).surjective L
  let y := fun i ↦ c (idx (.inl i))
  have eq : pack p y x = c := by
    funext j
    obtain ⟨a,rfl⟩ := (idx).surjective j
    cases a with
    | inl i => simp [pack,y]
    | inr e =>
      specialize he e
      change c ⬝ᵥ augment p v S (.inr e) = x e at he
      rw [dot_unit] at he
      simp [pack,he]
  refine ⟨y,fun i ↦ ?_⟩
  rw [eq]
  exact hi i

end DependencyBlock

open DependencyBlock in
/-- Contract the symmetric block and retain the original label IDs. -/
theorem coordinateMatroid_dependencyRadical [Fintype E] (hv : ∃ b, minor v b ≠ 0) :
    coordinateMatroid (maskedRadical (dependencySpace v) S) =
      (columnMatroid (augment p v S) (full p v S hv) ／ range Sum.inl).comap Sum.inr :=
  coordinateMatroid_contract _ _ _ (rows p v S)

end Applications.Matroid.FieldPlucker

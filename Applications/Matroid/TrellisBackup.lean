import Applications.Matroid.TrellisHeavy
import Applications.Matroid.RowSupport

/-! # Punctured binary subspaces supply backups without repeated columns -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker SyndromeDecoder Submodule Module Set

variable {E : Type*} {r : ℕ} {v : E → Fin (r+1) → Bit}

/-- Each column belongs to a subspace of dimension at least three whose
nonzero vectors all occur among the columns. -/
def Thick (v : E → Fin (r+1) → Bit) :=
  ∀ x, ∃ W : Submodule Bit (Fin (r+1) → Bit), 3 ≤ finrank Bit W ∧ v x ∈ W ∧
    ∀ z ∈ W, z ≠ 0 → z ∈ range v

/-- Restricting a subspace by one linear equation loses at most one dimension. -/
theorem kernel_loss {k U : Type*} [Field k] [AddCommGroup U] [Module k U]
    (L : U →ₗ[k] k) (W : Submodule k U) [FiniteDimensional k W] :
    finrank k W ≤ finrank k ↥(W ⊓ L.ker) + 1 := by
  have h := finrank_map_add_inf_ker W L
  have hb := Submodule.finrank_le (W.map L)
  rw [finrank_self] at hb
  omega

theorem Thick.translate (h : Thick v) (L : (Fin (r+1) → Bit) →ₗ[Bit] Bit)
    {x : E} (hx : L (v x) ≠ 0) :
    ∃ D : Submodule Bit (Fin (r+1) → Bit), 4 ≤ (D : Set (Fin (r+1) → Bit)).ncard ∧
      ∀ a ∈ D, v x + a ∈ range v ∧ L (v x + a) ≠ 0 := by
  obtain ⟨W,hw,hxw,hs⟩ := h x
  let D := W ⊓ LinearMap.ker L
  have hd : 2 ≤ finrank Bit D := by
    have hb := kernel_loss L W
    unfold D
    omega
  refine ⟨D,?_,?_⟩
  · rw [← Nat.card_coe_set_eq,Module.natCard_eq_pow_finrank (K := Bit),
      show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  intro a ha
  have hz : L (v x + a) ≠ 0 := by rw [map_add,LinearMap.mem_ker.mp ha.2,add_zero]; exact hx
  exact ⟨hs _ (W.add_mem hxw ha.1) (fun he => hz (he ▸ L.map_zero)),hz⟩

theorem Thick.backup (h : Thick v) : Backup v := by
  intro U x hx
  obtain ⟨L,hxL,hu⟩ := exists_le_ker_of_notMem hx
  obtain ⟨D,hd,hs⟩ := h.translate L hxL
  obtain ⟨a,ha,ha0⟩ := exists_ne_of_one_lt_ncard
    (show 1 < (D : Set (Fin (r+1) → Bit)).ncard by omega) 0
  have hc : ({a,0} : Set _).ncard < (D : Set (Fin (r+1) → Bit)).ncard := by rw [ncard_pair ha0]; omega
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_ncard_lt_ncard hc
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hba
  have ht (z) (hz : z ∈ D) (hne : z ≠ 0) :
      v x + z ∈ span Bit (v '' {y | y ≠ x ∧ v y ∉ U}) := by
    obtain ⟨⟨y,hy⟩,hl⟩ := hs z hz
    apply subset_span
    refine ⟨y,⟨?_,?_⟩,hy⟩
    · rintro rfl
      exact hne (add_left_cancel ((add_zero _).trans hy)).symm
    exact fun h => hl (hy ▸ LinearMap.mem_ker.mp (hu h))
  have he : v x + a + (v x + b) + (v x + (a+b)) = v x := by
    have twice (u : Fin (r+1) → Bit) : u + u = 0 := funext fun i => CharTwo.add_self_eq_zero (u i)
    rw [add_add_add_comm (v x) a (v x) b,twice,zero_add,add_left_comm (a+b),twice,add_zero]
  exact he ▸ add_mem (add_mem (ht a ha ha0) (ht b hb hba.2))
    (ht (a+b) (D.add_mem ha hb) (by
      intro hab
      apply hba.1
      exact funext fun i => (CharTwo.add_eq_zero.mp
        (show a i + b i = 0 from congrFun hab i)).symm))

theorem Thick.dual_weight [Fintype E] (h : Thick v) {w : E → Bit}
    (hw : w ∈ rowSpace v) (hn : w ≠ 0) : 4 ≤ (Function.support w).ncard := by
  obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear v w).mp hw
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨D,hd,hs⟩ := h.translate L (x := x) (by rw [hL]; exact hx)
  have ht : (v x + ·) '' (D : Set (Fin (r+1) → Bit)) ⊆ v '' Function.support w := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨y,hy⟩,hl⟩ := hs z hz
    exact ⟨y,show w y ≠ 0 by rw [← hL,hy]; exact hl,hy⟩
  refine hd.trans (le_trans ?_ (ncard_image_le (f := v) (s := Function.support w)))
  exact ncard_le_ncard_of_injOn (v x + ·) (fun z hz => ht ⟨z,hz,rfl⟩)
    (fun _ _ _ _ he => add_left_cancel he)

end Applications.Matroid.TrellisOrder

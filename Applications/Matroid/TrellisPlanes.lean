import Applications.Matroid.TrellisHeavy

/-! # Two binary hyperplanes with repeated basis directions -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Planes
open SyndromeDecoder Module Submodule Set

variable (r s m : ℕ)

def axis : Fin r → Fin (r+1) → Bit :=
  (Pi.basisFun Bit (Fin (r+1))) ∘ Fin.castSucc

def A := span Bit (range (axis r))

/-- Total parity. Changing the last basis vector by adding the first one
also gives the presentation using parity of the first r coordinates. -/
def parity : (Fin (r+1) → Bit) →ₗ[Bit] Bit where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

def B := LinearMap.ker (parity r)

theorem rank_A : finrank Bit (A r) = r := by
  have hi : LinearIndependent Bit (axis r) :=
    (Pi.basisFun Bit (Fin (r+1))).linearIndependent.comp _ (Fin.castSucc_injective _)
  rw [A,finrank_span_eq_card hi,Fintype.card_fin]

theorem parity_single (i : Fin (r+1)) (b : Bit) : parity r (Pi.single i b) = b := by
  simp [parity,Pi.single_apply]

theorem rank_B : finrank Bit (B r) = r := by
  have ht : LinearMap.range (parity r) = ⊤ :=
    LinearMap.range_eq_top.mpr (fun b => ⟨_,parity_single r 0 b⟩)
  have h := LinearMap.finrank_range_add_finrank_ker (parity r)
  rw [ht,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at h
  unfold B
  omega

theorem axis_mem (i : Fin r) : axis r i ∈ A r := subset_span (mem_range_self i)

theorem axis_out (i : Fin r) : axis r i ∉ B r := by
  rw [B,LinearMap.mem_ker,axis,Function.comp_apply,Pi.basisFun_apply,parity_single]
  exact one_ne_zero

theorem full (hr : 0 < r) : A r ⊔ B r = ⊤ := by
  by_contra h
  have he := plane_maximal (rank_B r) h le_sup_right
  exact axis_out r ⟨0,hr⟩ ((show A r ≤ B r from sup_eq_right.mp he) (axis_mem r _))

abbrev Extra := Fin s × Fin m
abbrev Core := (A r × Bool) ⊕ (B r × Bool)
abbrev Label := Extra s m ⊕ Extra s m ⊕ Core (s+s)

def columns : Label s m → Fin (s+s+1) → Bit
  | .inl x => axis (s+s) (Fin.castAdd s x.1)
  | .inr (.inl y) => axis (s+s) (Fin.natAdd s y.1)
  | .inr (.inr (.inl a)) => a.1.val
  | .inr (.inr (.inr b)) => b.1.val

theorem cover (hs : 0 < s) : PlaneCover (columns s m) (A (s+s)) (B (s+s)) where
  left := rank_A _
  right := rank_B _
  full := full _ (by omega)
  support := by
    ext x
    constructor
    · rintro ⟨a|b|a|b,rfl⟩
      · exact Or.inl (axis_mem _ _)
      · exact Or.inl (axis_mem _ _)
      · exact Or.inl a.1.property
      exact Or.inr b.1.property
    rintro (ha|hb)
    · exact ⟨.inr (.inr (.inl (⟨x,ha⟩,false))),rfl⟩
    exact ⟨.inr (.inr (.inr (⟨x,hb⟩,false))),rfl⟩

theorem copied : Copied (columns s m) := by
  rintro (x|y|⟨a,b⟩|⟨a,b⟩)
  · exact ⟨.inr (.inr (.inl (⟨_,axis_mem _ (Fin.castAdd s x.1)⟩,false))),by simp,rfl⟩
  · exact ⟨.inr (.inr (.inl (⟨_,axis_mem _ (Fin.natAdd s y.1)⟩,false))),by simp,rfl⟩
  · exact ⟨.inr (.inr (.inl (a,!b))),by cases b <;> simp,rfl⟩
  exact ⟨.inr (.inr (.inr (a,!b))),by cases b <;> simp,rfl⟩

theorem heavy : Heavy (columns s m) (A (s+s)) (B (s+s)) m := by
  apply span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨axis_out _ i,?_⟩
  obtain ⟨x|y,rfl⟩ := (finSumFinEquiv (m := s) (n := s)).surjective i
  · exact ⟨⟨fun j => .inl (x,j),by intro a b; simp⟩,fun _ => rfl⟩
  exact ⟨⟨fun j => .inr (.inl (y,j)),by intro a b; simp⟩,fun _ => rfl⟩

end Applications.Matroid.TrellisOrder.Planes

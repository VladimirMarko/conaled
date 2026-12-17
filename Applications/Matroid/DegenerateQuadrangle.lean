import Applications.Matroid.BasisQuadrangle
import Applications.Matroid.DegenerateRelations
import Applications.Matroid.ExchangeSigns
import Applications.Matroid.SignedComplement

/-! # Degenerate quadrangles after forgetting signs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Set Quadrangles
variable {E F K : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommMonoidWithZero K] {r : ℕ} {M : _root_.Matroid E} {p : PluckerCoordinates F E r}
  {φ : F →*₀ K}

/-- Forgetting the sign makes a coordinate independent of its listing. -/
theorem BasisListing.sign_free (L : BasisListing M r) (hφ : φ Tract.epsilon = 1)
    (p : PluckerCoordinates F E r) {v : Fin r → E} (hv : Function.Injective v)
    (hb : M.IsBase (range v)) : φ (p v) = φ (p (L.tuple (range v))) := by
  obtain ⟨σ,hσ⟩ := L.reindex hb hv rfl
  conv_lhs => rw [← hσ,p.apply_perm,map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h,map_one,map_one,one_mul]
  rw [h,show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
    InitialTract.evaluateMonoid_epsilon,hφ,one_mul]

namespace BasisQuadrangle
variable (Q : BasisQuadrangle M)

private theorem crossed {n : ℕ} {z : Fin (n+1) → E} {w : Fin n → E}
    (hp : PluckerCoordinates F E (n+1)) (hs : ∀ S, M.IsBase S ↔ hp.IsBase S)
    (hz : range z = Q.D) (hi : Function.Injective z) (hw : range w = Q.B \ {Q.a})
    (h : ¬ Q.Nondegenerate) (k : Fin (n+1)) (hk : z k ≠ Q.x) :
    hp.relationTerms (Fin.cons Q.a z) w k.succ = 0 := by
  by_cases hm : z k ∈ range w
  · exact hp.relationTerms_zero_of_mem _ _ _ (by simpa using hm)
  rw [PluckerCoordinates.relationTerms,Fin.cons_comp_succ_succAbove,Fin.cons_succ]
  have hy : z k = Q.y := by
    have ht := hz.subset (mem_range_self k)
    rw [hw] at hm
    simp only [D,A,mem_replace,mem_sdiff,mem_singleton_iff] at ht hm
    grind
  by_contra hn
  obtain ⟨hn₁,hn₂⟩ := mul_ne_zero_iff.mp hn
  have h₁ := (hs _).mpr ((hp.isBase_range _).mpr (mul_ne_zero_iff.mp hn₁).2)
  have h₂ := (hs _).mpr ((hp.isBase_range _).mpr hn₂)
  change M.IsBase (range (Fin.cons Q.a (z ∘ k.succAbove))) at h₁
  rw [Fin.range_cons,PluckerCoordinates.range_delete hi,hz,hy] at h₁
  rw [Fin.range_cons,hw,hy] at h₂
  have he : insert Q.a (Q.D \ {Q.y}) = replace Q.B Q.b Q.x := by
    have := Q.first.inside
    have := Q.second.outside
    have := Q.left_ne
    have := Q.right_ne
    have := Q.first.outside
    have := Q.second.inside
    ext; simp only [D,A,mem_insert_iff,mem_sdiff,mem_singleton_iff,mem_replace]; grind
  rw [he] at h₁
  exact h ⟨⟨Q.first.inside,Q.second.outside,h₂⟩,⟨Q.second.inside,Q.first.outside,h₁⟩⟩

/-- The relation on a :: D and B−a has only the leading and x terms
when either crossed exchange is impossible. The observation φ need
only preserve multiplication, zero and one and forget the sign. -/
theorem degenerate (h : ¬ Q.Nondegenerate) (hp : p.Strong)
    (hs : ∀ S, M.IsBase S ↔ p.IsBase S) (hφ : φ Tract.epsilon = 1)
    (q : Set E → K) (hq : ∀ v, M.IsBase (range v) → φ (p v) = q (range v)) :
    q Q.B * q Q.D = q Q.A * q Q.C := by
  obtain ⟨u,hu,hu'⟩ := (hs _).mp Q.base
  obtain ⟨z,hz,hz'⟩ := (hs _).mp Q.both.base
  have hd : range z = Q.D := hz
  have hi := p.injective_of_ne_zero hz'
  have hu₁ := p.injective_of_ne_zero hu'
  obtain ⟨l,hl⟩ := hu.symm.subset Q.first.inside
  cases r with
  | zero => exact Fin.elim0 l
  | succ n =>
    let w := u ∘ l.succAbove
    have hw : range w = Q.B \ {Q.a} := by
      rw [PluckerCoordinates.range_delete hu₁,hu,hl]
    have hxb := Q.first.outside
    have hbb := Q.second.inside
    have hab := Q.left_ne
    have ha := Q.first.inside
    have hy := Q.second.outside
    have hxy := Q.right_ne
    obtain ⟨j,hj⟩ := hd.symm.subset (show Q.x ∈ Q.D by
      simp only [D,A,mem_replace]; grind)
    let v : Fin (n+2) → E := Fin.cons Q.a z
    have hh := (Tract.nullFamily_pair_iff (p.relationTerms v w) (Fin.succ_ne_zero j).symm
      (by
        intro k hk hk'
        cases k using Fin.cases with
        | zero => exact (hk rfl).elim
        | succ k =>
          exact Q.crossed p hs hd hi hw h k (fun he ↦ hk' (congrArg Fin.succ
            (hi (he.trans hj.symm)))))).mp (hp v w)
    have hr : range (Fin.cons Q.a (j.removeNth z)) = Q.C := by
      change range (Fin.cons Q.a (z ∘ j.succAbove)) = _
      rw [Fin.range_cons,PluckerCoordinates.range_delete hi,hd,hj]
      ext; simp only [D,C,A,mem_insert_iff,mem_sdiff,mem_singleton_iff,mem_replace]; grind
    have ht : range (Fin.cons Q.x w) = Q.A := by rw [Fin.range_cons,hw]; rfl
    have hb : range (Fin.cons Q.a w) = Q.B := by
      rw [Fin.range_cons,hw,insert_sdiff_singleton,insert_eq_of_mem ha]
    have eval {S : Set E} (hS : M.IsBase S) {b} (he : range b = S) : φ (p b) = q S :=
      (hq b (he.symm ▸ hS)).trans (congrArg q he)
    have he := congrArg φ hh
    simp only [PluckerCoordinates.relationTerms,v,Fin.cons_comp_succ_succAbove,Fin.cons_succ,
      Fin.cons_zero,hj,map_mul,map_pow,hφ,one_pow,one_mul] at he
    change φ (p (Fin.cons Q.a (j.removeNth z))) * φ (p (Fin.cons Q.x w)) =
      φ (p z) * φ (p (Fin.cons Q.a w)) at he
    rw [eval Q.second.base hr,eval Q.first.base ht,eval Q.both.base hd,eval Q.base hb] at he
    exact (mul_comm _ _).trans (he.symm.trans (mul_comm _ _))

end BasisQuadrangle
end Applications.Matroid

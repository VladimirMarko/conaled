import Applications.Matroid.TrellisEdges
import Applications.Matroid.TrellisCloudRatio

/-! # Separate optima under a doubled peak budget -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder
open scoped Classical

variable {P : Type*} (size cost : P → ℕ)

def Minimizes (budget : ℕ) (p : P) :=
  size p ≤ budget ∧ ∀ q, size q ≤ budget → cost p ≤ cost q

/-- Both minima are attained over all orders, with no prescribed optimizers. -/
structure DoubledGap (b k : ℕ) : Prop where
  minimum : IsLeast (Set.range size) b
  lower : ∃ p, Minimizes size cost b p
  upper : ∃ q, Minimizes size cost (2*b) q
  ratio : ∀ p q, Minimizes size cost b p → Minimizes size cost (2*b) q →
    k * cost q < cost p

private theorem exists_minimizer {b : ℕ} {p : P} (h : size p ≤ b) :
    ∃ q, Minimizes size cost b q := by
  have hex : ∃ n, ∃ q, size q ≤ b ∧ cost q = n := ⟨_,p,h,rfl⟩
  obtain ⟨q,hq,he⟩ := Nat.find_spec hex
  exact ⟨q,hq,fun u hu => he.trans_le (Nat.find_min' hex ⟨u,hu,rfl⟩)⟩

variable {E : Type*} [Fintype E] {r w k : ℕ} {v : E → Fin r → Bit}

private theorem Gap.transfer (g : Gap v w (2*k))
    (a f : (E ≃ Fin (Fintype.card E)) → ℕ)
    (ha : ∀ p, a p = 2 ^ orderWidth p.symm (dependencySpace v))
    (hf : ∀ p, work v p ≤ 2 * f p ∧ f p ≤ work v p) :
    DoubledGap a f (2^w) k := by
  have hmin : IsLeast (Set.range a) (2^w) := by
    obtain ⟨p,hp⟩ := g.minimum.1
    refine ⟨⟨p,(ha p).trans (congrArg (2^·) hp)⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    rw [ha]
    exact Nat.pow_le_pow_right (by decide) (g.minimum.2 ⟨q,rfl⟩)
  obtain ⟨u,hu⟩ := hmin.1
  refine ⟨hmin,exists_minimizer a f hu.le,exists_minimizer a f (p := u) (by omega),?_⟩
  intro p q hp hq
  obtain ⟨x,hx⟩ := g.lower
  obtain ⟨y,hy⟩ := g.upper
  have h := (g.ratio x y hx hy).2 p (fun _ _ => 0)
  rw [tests_work,tests_work] at h
  have hl := hx.2 p ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((ha p).symm.trans_le hp.1))
  have hh := hq.2 y (by
    rw [ha,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hy.1)
  apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_left _ (hh.trans (hf y).2)).trans_lt
    (h.trans_le (hl.trans (hf p).1))

theorem Gap.ranks (g : Gap v w (2*k)) :
    DoubledGap (fun p : E ≃ Fin (Fintype.card E) => rankPeak p.symm (dependencySpace v))
      (fun p => rankSum p.symm (dependencySpace v)) (2^w) k := by
  refine g.transfer _ _ (fun _ => rankPeak_eq _ _) fun p => ?_
  rw [work_rank]
  omega

theorem Gap.branches (g : Gap v w (2*k)) :
    DoubledGap (fun p : E ≃ Fin (Fintype.card E) => (canonical p.symm (dependencySpace v)).peak)
      (fun p => edges p.symm (dependencySpace v)) (2^w) k := by
  refine g.transfer _ _ (fun p => ?_) fun p => ?_
  · rw [canonical_peak,show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2]
  rw [work_rank]
  have h := edge_bounds p.symm (dependencySpace v)
  omega

end Applications.Matroid.TrellisOrder

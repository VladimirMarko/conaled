import Applications.Matroid.TrellisCloudOrder

/-! # A width-dependent separation of optimal test counts without parallel or series pairs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder Set
open scoped Classical _root_.Matroid

variable {E : Type*} [Fintype E] {r : ℕ} (v : E → Fin r → Bit)

/-- A mathematical specification for a width-constrained selector. -/
def BestAt (w : ℕ) (p : E ≃ Fin (Fintype.card E)) :=
  orderWidth p.symm (dependencySpace v) ≤ w ∧
    ∀ q : E ≃ Fin (Fintype.card E), orderWidth q.symm (dependencySpace v) ≤ w →
      work v p ≤ work v q

theorem exists_best {w : ℕ} (p : E ≃ Fin (Fintype.card E))
    (hp : orderWidth p.symm (dependencySpace v) ≤ w) : ∃ q, BestAt v w q := by
  have h : ∃ n, ∃ q : E ≃ Fin (Fintype.card E),
      orderWidth q.symm (dependencySpace v) ≤ w ∧ work v q = n := ⟨_,p,hp,rfl⟩
  obtain ⟨q,hq,he⟩ := Nat.find_spec h
  exact ⟨q,hq,fun u hu => he.trans_le (Nat.find_min' h ⟨u,hu,rfl⟩)⟩

theorem tests_work (layout : E ≃ Fin (Fintype.card E)) (fee : E → Bit → ℤ)
    (p : E ≃ Fin (Fintype.card E)) :
    tests layout v fee (List.ofFn p.symm) = work v p := by
  rw [tests_eq,price_work]

theorem BestAt.optimal {v : E → Fin r → Bit} {w : ℕ} {p : E ≃ Fin (Fintype.card E)}
    (h : BestAt v w p) (layout : E ≃ Fin (Fintype.card E)) (fee : E → Bit → ℤ)
    (q : E ≃ Fin (Fintype.card E)) (hq : orderWidth q.symm (dependencySpace v) ≤ w) :
    tests layout v fee (List.ofFn p.symm) ≤ tests layout v fee (List.ofFn q.symm) := by
  rw [tests_work,tests_work]
  exact h.2 q hq

namespace Cloud

private theorem growth {a : ℕ} (ha : 12 ≤ a) : 32*(a+a+1) < 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih => rw [pow_succ]; omega

private theorem arithmetic (s t k : ℕ) (hs : 0 < s) (ht : t = (s+s)+s+1)
    (hk : k * (32*(s+1)) < 2^s) :
    k * ((2^(s+s+1) + (s+s+1) * 2^(1+t)) * (2 * 2^(s+1+t)) +
      2^(s+s+1) * (2 * 2^(s+s+t+1))) <
      (2^(t-1)-1) * (2 * 2^(s+s+t)) := by
  let M := 2^(t-1)
  let H := 2^(s+t)
  have hm : 2 ≤ M := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ t-1 by omega)
  have h1 : 2^(s+s+1) ≤ 2*M := by
    rw [mul_comm 2,show M = 2^(t-1) from rfl,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^(1+t) = 4*M := by
    rw [show 1+t = 2+(t-1) by omega,pow_add]
    rfl
  have h3 : 2^(s+1+t) = 2*H := by rw [show s+1+t = 1+(s+t) by omega,pow_add]; rfl
  have h4 : 2^(s+s+t) = 2^s * H := by rw [add_assoc s s t,pow_add]
  have h5 : 2^(s+s+1) * 2^(s+s+t) = 2*M*H := by
    unfold M H
    rw [← pow_add,show 2 * 2^(t-1) = 2^(1+(t-1)) by rw [pow_add,pow_one],← pow_add]
    congr 1
    omega
  have hu : (2^(s+s+1) + (s+s+1) * 2^(1+t)) * (2 * 2^(s+1+t)) +
      2^(s+s+1) * (2 * 2^(s+s+t+1)) ≤ 32*(s+1)*M*H := by
    rw [h2,h3,pow_succ 2 (s+s+t)]
    have hy := Nat.mul_le_mul_right (2 * (2 * H)) h1
    nlinarith
  refine lt_of_le_of_lt (Nat.mul_le_mul_left k hu) ?_
  rw [h4]
  calc
    _ = k * (32*(s+1)) * (M*H) := by ring
    _ < 2^s * (M*H) := Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right (2^s*H) (show M ≤ (M-1)*2 by omega)
      change _ ≤ (M-1) * _
      nlinarith

end Cloud

/-- Both optima exist. Every optimizer at the larger cap spends the extra
dimension, and the strict factor compares actual candidate counts. -/
structure Gap (w k : ℕ) : Prop where
  minimum : IsLeast (range (fun p : E ≃ Fin (Fintype.card E) =>
    orderWidth p.symm (dependencySpace v))) w
  lower : ∃ p, BestAt v w p
  upper : ∃ q, BestAt v (w+1) q
  ratio : ∀ p q, BestAt v w p → BestAt v (w+1) q →
    orderWidth q.symm (dependencySpace v) = w+1 ∧
      ∀ (layout : E ≃ Fin (Fintype.card E)) (fee : E → Bit → ℤ),
        k * tests layout v fee (List.ofFn q.symm) < tests layout v fee (List.ofFn p.symm)

theorem gap_of_bounds {w k l u : ℕ} (hk : 1 ≤ k) (hg : k*u < l)
    (narrow : ∃ p : E ≃ Fin (Fintype.card E), price (dependencySpace v) .peak (List.ofFn p.symm) ≤ w)
    (wide : ∃ p : E ≃ Fin (Fintype.card E), work v p ≤ u)
    (ambient : r = w+1)
    (lower : ∀ p : E ≃ Fin (Fintype.card E),
      price (dependencySpace v) .peak (List.ofFn p.symm) ≤ w →
      price (dependencySpace v) .peak (List.ofFn p.symm) = w ∧ l ≤ work v p) :
    Gap v w k := by
  obtain ⟨a,ha⟩ := narrow
  obtain ⟨b,hb⟩ := wide
  have hA : orderWidth a.symm (dependencySpace v) = w := by
    rw [← peak_eq]
    exact (lower a ha).1
  have hB : orderWidth b.symm (dependencySpace v) ≤ w+1 := by
    rw [← peak_eq,peak_iff]
    intro i _
    refine (cut_bounds _ _ _).1.trans ((Submodule.finrank_le _).trans ?_)
    rw [Module.finrank_pi,Fintype.card_fin,ambient]
  refine ⟨⟨⟨a,hA⟩,?_⟩,exists_best v a hA.le,exists_best v b hB,?_⟩
  · rintro _ ⟨p,rfl⟩
    dsimp only
    rw [← peak_eq]
    exact le_of_not_gt fun h => h.ne (lower p h.le).1
  intro p q hp hq
  have hu := (hq.2 b hB).trans hb
  have ht := lt_of_le_of_lt (Nat.mul_le_mul_left k hu) hg
  constructor
  · apply le_antisymm hq.1
    by_contra! h
    have hl := (lower q (by rw [peak_eq]; omega)).2
    exact (lt_irrefl _ (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hk) (ht.trans_le hl)))
  intro layout fee
  rw [tests_work,tests_work]
  exact ht.trans_le (lower p (by rw [peak_eq]; exact hp.1)).2

namespace Cloud

theorem gap (s t k : ℕ) (hs : 3 ≤ s+s) (ht : t = s+s+s+1)
    (hk : 1 ≤ k) (hsize : k * (32*(s+1)) < 2^s) :
    Gap (column (s+s) t) (s+s+t) k := by
  apply gap_of_bounds _ hk (arithmetic s t k (by omega) ht hsize)
    (narrow_order _ _) (wide_order _ _ (by omega)) rfl
  intro p hp
  have h := (localCover (r := s+s) (t := t)).rigid (by omega)
  have hb := (thick hs (show 2 ≤ t by omega)).backup
  exact ⟨(h.separate p hb ((peak_iff _ _ _).mp le_rfl) hp).1,
    h.spread_bound p hb (spread (by omega)) hp⟩

private theorem triangle {X : Type*} [Fintype X] {n : ℕ} (u : X → Fin n → Bit)
    (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (he : u x + u y = u z) :
    ∃ w ∈ dependencySpace u, w ≠ 0 ∧ (Function.support w).ncard = 3 := by
  let S : Finset X := {x,y,z}
  let w := fun i => if i ∈ S then (1 : Bit) else 0
  have hs : Function.support w = (S : Set X) := by ext; simp [Function.mem_support,w]
  refine ⟨w,(mem_dependencySpace_iff_sum _ _).mpr ?_,?_,?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ S)
      (show ∀ i ∈ Finset.univ, i ∉ S → w i • u i = 0 by
        intro i _ hi; simp [w,hi])]
    rw [Finset.sum_congr rfl (show ∀ i ∈ S, w i • u i = u i by
      intro i hi; simp [w,hi])]
    simp only [S,Finset.sum_insert (by simp [hxy,hxz] : x ∉ ({y,z} : Finset X)),
      Finset.sum_pair hyz,← add_assoc,he]
    exact funext fun i => CharTwo.add_self_eq_zero (u z i)
  · intro hw
    have := congrFun hw x
    simp [w,S] at this
  rw [hs,ncard_coe_finset]
  simp [S,hxy,hxz,hyz]

theorem distance_three {r t : ℕ} (hr : 3 ≤ r) :
    IsLeast {d | ∃ w ∈ dependencySpace (column r t), w ≠ 0 ∧ (Function.support w).ncard = d} 3 := by
  constructor
  · let W := base t (Planes.A r)
    have hw : 2 < (W : Set (Vec (r+t))).ncard := by
      rw [card_space,show Module.finrank Bit W = r by unfold W; rw [rank_base,Planes.rank_A]]
      exact lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_right (by decide) hr)
    obtain ⟨a,ha,ha0⟩ := exists_ne_of_one_lt_ncard (lt_trans (by decide : 1 < 2) hw) 0
    obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_ncard_lt_ncard ((ncard_pair ha0).trans_lt hw)
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hba
    have hab : a+b ≠ 0 := by
      intro h
      exact hba.1 (funext fun i => (CharTwo.add_eq_zero.mp
        (show a i + b i = 0 from congrFun h i)).symm)
    let f (x : Vec (r+t)) (hx : x ∈ W) (hn : x ≠ 0) : Label r t :=
      ⟨x,Or.inl (Or.inl (Or.inl hx)),hn⟩
    refine triangle (column r t) (f a ha ha0) (f b hb hba.2)
      (f (a+b) (W.add_mem ha hb) hab) ?_ ?_ ?_ rfl
    · exact fun h => hba.1 (Subtype.mk.inj h).symm
    · exact fun h => hba.2 (add_left_cancel ((add_zero a).trans (Subtype.mk.inj h))).symm
    exact fun h => ha0 (add_right_cancel ((zero_add b).trans (Subtype.mk.inj h))).symm
  rintro _ ⟨w,hw,hn,rfl⟩
  exact check_weight Subtype.val_injective (column_ne _ _) w hw hn

/-- At width 10a+1 the factor exceeds 2^a, hence also the seventh root of
the length. The primal distance stays three while the dual distance grows. -/
theorem quantitative {a : ℕ} (ha : 12 ≤ a) :
    let s := a+a
    let r := s+s
    let t := r+s+1
    let C := dependencySpace (column r t)
    Gap (column r t) (10*a+1) (2^a) ∧ Fintype.card (Label r t) ≤ (2^a)^7 ∧
      IsSimple (coordinateMatroid C) ∧ IsSimple (coordinateMatroid C)✶ ∧
      IsLeast {d | ∃ w ∈ C, w ≠ 0 ∧ (Function.support w).ncard = d} 3 ∧
      ∀ w ∈ codeDual C, w ≠ 0 → 2^(6*a+1) ≤ (Function.support w).ncard := by
  intro s r t C
  have hr : 3 ≤ r := by omega
  have ht : 2 ≤ t := by omega
  have h := growth ha
  obtain ⟨hm,hd⟩ := simple_pair Subtype.val_injective (column_ne r t) (thick hr ht)
  refine ⟨?_,?_,hm,hd,distance_three hr,?_⟩
  · rw [show 10*a+1 = r+t by omega]
    refine gap s t _ hr rfl (Nat.two_pow_pos _) ?_
    change _ < 2^(a+a)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
  · refine (label_card (by omega)).trans ?_
    have hu : 2^(r+1) ≤ 2^(1+t) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc : (r+2)*4 ≤ 2^a := by omega
    rw [← pow_mul,show a*7 = a+6*a by omega,pow_add 2 a (6*a)]
    apply le_trans _ (Nat.mul_le_mul_right (2^(6*a)) hc)
    rw [show 1+t = 2+6*a by omega,pow_add 2 2 (6*a)] at hu ⊢
    nlinarith
  intro w hw hn
  have he : codeDual C = rowSpace (column r t) := by
    unfold C
    rw [← rowSpace_orthogonal]
    exact codeDual_twice _
  rw [he] at hw
  rw [show 6*a+1 = t by omega]
  exact dual_weight (by omega) hw hn

end Cloud
end Applications.Matroid.TrellisOrder

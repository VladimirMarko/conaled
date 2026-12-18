import Applications.Matroid.TrellisPlanes

/-! # One more state dimension permits an unbounded factor in candidate savings -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Planes
open FieldPlucker SyndromeDecoder Module Submodule Set
open scoped Classical

private def block {X Y : Type} [Fintype X] [Fintype Y]
    (a : X ≃ Fin (Fintype.card X)) (b : Y ≃ Fin (Fintype.card Y)) :
    X ⊕ Y ≃ Fin (Fintype.card (X ⊕ Y)) :=
  ((Equiv.sumCongr a b).trans finSumFinEquiv).trans (finCongr Fintype.card_sum.symm)

variable (s m : ℕ)

/-- Both batches of extra labels before the two complete planes. -/
def narrow : Label s m ≃ Fin (Fintype.card (Label s m)) :=
  block (Fintype.equivFin _) (block (Fintype.equivFin _)
    (block (Fintype.equivFin _) (Fintype.equivFin _)))

/-- Keep one batch at each end. -/
def wide : Label s m ≃ Fin (Fintype.card (Label s m)) :=
  block (Fintype.equivFin _)
    (((Equiv.sumComm _ _).trans (block (Fintype.equivFin _) (Fintype.equivFin _))).trans
      (finCongr (Fintype.card_congr (Equiv.sumComm _ _))))

theorem narrow_le :
    price (dependencySpace (columns s m)) .peak (List.ofFn (narrow s m).symm) ≤ s+s := by
  rw [peak_iff]
  intro i _
  let b := Fintype.card (Extra s m) + (Fintype.card (Extra s m) + Fintype.card (A (s+s) × Bool))
  by_cases hi : i ≤ b
  · have hl : leftSpan (columns s m) (narrow s m) i ≤ A (s+s) := by
      apply span_le.mpr
      rintro _ ⟨x|y|a|c,h,rfl⟩
      · exact axis_mem _ _
      · exact axis_mem _ _
      · exact a.1.property
      change Fintype.card (Extra s m) + (Fintype.card (Extra s m) +
        (Fintype.card (A (s+s) × Bool) + ((Fintype.equivFin _) c).val)) < i at h
      unfold b at hi
      omega
    exact (cut_bounds _ _ _).1.trans ((finrank_mono hl).trans_eq (rank_A _))
  have hr : rightSpan (columns s m) (narrow s m) i ≤ B (s+s) := by
    apply span_le.mpr
    rintro _ ⟨x|y|a|c,h,rfl⟩
    · change ¬ ((Fintype.equivFin _) x).val < i at h
      unfold b at hi
      omega
    · change ¬ Fintype.card (Extra s m) + ((Fintype.equivFin _) y).val < i at h
      unfold b at hi
      omega
    · change ¬ Fintype.card (Extra s m) + (Fintype.card (Extra s m) +
        ((Fintype.equivFin _) a).val) < i at h
      unfold b at hi
      omega
    exact c.1.property
  exact (cut_bounds _ _ _).2.trans ((finrank_mono hr).trans_eq (rank_B _))

private theorem first_batch (x : Extra s m) :
    atCut (columns s m) (wide s m) (wide s m (.inl x)).val ≤ s := by
  let f : Fin s → Fin (s+s+1) → Bit := fun i => axis (s+s) (Fin.castAdd s i)
  have hl : leftSpan (columns s m) (wide s m) (wide s m (.inl x)).val ≤ span Bit (range f) := by
    apply span_mono
    rintro _ ⟨z|z,h,rfl⟩
    · exact ⟨z.1,rfl⟩
    change (wide s m (.inr z)).val < (wide s m (.inl x)).val at h
    simp only [wide,block,Equiv.trans_apply,finCongr_apply,Fin.val_cast,
      Equiv.sumCongr_apply,Sum.map_inr,Sum.map_inl,finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  refine (cut_bounds _ _ _).1.trans ((finrank_mono hl).trans ?_)
  exact (finrank_range_le_card f).trans_eq (Fintype.card_fin _)

private theorem last_batch (x : Extra s m) :
    atCut (columns s m) (wide s m) (wide s m (.inr (.inl x))).val ≤ s := by
  let f : Fin s → Fin (s+s+1) → Bit := fun i => axis (s+s) (Fin.natAdd s i)
  have hr : rightSpan (columns s m) (wide s m) (wide s m (.inr (.inl x))).val ≤
      span Bit (range f) := by
    apply span_mono
    rintro _ ⟨z|z|z,h,rfl⟩
    · change ¬ ((Fintype.equivFin _) z).val < Fintype.card (Extra s m) +
        (Fintype.card (Core (s+s)) + ((Fintype.equivFin _) x).val) at h
      omega
    · exact ⟨z.1,rfl⟩
    change ¬ Fintype.card (Extra s m) + ((Fintype.equivFin _) z).val <
      Fintype.card (Extra s m) + (Fintype.card (Core (s+s)) + ((Fintype.equivFin _) x).val) at h
    omega
  refine (cut_bounds _ _ _).2.trans ((finrank_mono hr).trans ?_)
  exact (finrank_range_le_card f).trans_eq (Fintype.card_fin _)

theorem ambient_bound (p : Label s m ≃ Fin (Fintype.card (Label s m))) (i : ℕ) :
    atCut (columns s m) p i ≤ s+s+1 := by
  apply (cut_bounds _ _ _).1.trans
  exact (Submodule.finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_fin])

theorem core_card (r : ℕ) : Fintype.card (Core r) = 4 * 2^r := by
  have ha : Fintype.card (A r) = 2^r := by
    rw [Module.card_eq_pow_finrank (K := Bit),rank_A,show Fintype.card Bit = 2 by exact ZMod.card 2]
  have hb : Fintype.card (B r) = 2^r := by
    rw [Module.card_eq_pow_finrank (K := Bit),rank_B,show Fintype.card Bit = 2 by exact ZMod.card 2]
  unfold Core
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,ha,hb,Fintype.card_bool]
  omega

private theorem sum_batch {X : Type} [Fintype X] (f : X → ℕ) (d : ℕ) (h : ∀ x, f x ≤ d) :
    ∑ x, 2 * 2^f x ≤ Fintype.card X * (2 * 2^d) := by
  simpa only [Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun x => 2 * 2^f x) (2 * 2^d)
      (fun x _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (h x)))

theorem wide_bound :
    work (columns s m) (wide s m) ≤
      2 * (s+s) * m * 2^s + 2^(2*(s+s)+4) := by
  rw [work_labels,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine (Nat.add_le_add (sum_batch _ s (first_batch s m))
    (Nat.add_le_add (sum_batch _ s (last_batch s m))
      (sum_batch _ (s+s+1) (fun _ => ambient_bound _ _ _ _)))).trans_eq ?_
  unfold Extra
  rw [core_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    pow_succ,pow_add 2 (2*(s+s)),two_mul (s+s),pow_add]
  ring

theorem min_width (hs : 0 < s) (p : Label s m ≃ Fin (Fintype.card (Label s m))) :
    s+s ≤ price (dependencySpace (columns s m)) .peak (List.ofFn p.symm) := by
  by_contra! h
  have he := (cover s m hs).separate p (copied s m)
    ((peak_iff _ _ _).mp le_rfl) h.le
  exact h.ne he.1

private theorem exponent (k : ℕ) : ∃ s : ℕ, 0 < s ∧ k * (4*s + 2) < 2^s := by
  let t := 10 * (k+1)
  have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
  refine ⟨t+t,by omega,?_⟩
  rw [pow_add]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul h h)
  unfold t
  nlinarith

private theorem gap (k : ℕ) (hk : k * (4*s + 2) < 2^s) (hm : m = 2^(2*(s+s)+3)) :
    k * (2 * (s+s) * m * 2^s + 2^(2*(s+s)+4)) < (m-1) * (2 * 2^(s+s)) := by
  have hm2 : 2 ≤ m := by
    rw [hm,pow_succ]
    have := Nat.two_pow_pos (2*(s+s)+2)
    omega
  have he : 2^(2*(s+s)+4) = 2*m := by rw [hm,pow_succ]; ring
  rw [he,pow_add]
  calc
    _ ≤ k * (4*s+2) * 2^s * m := by
      have h := Nat.mul_le_mul_left (2*k*m) (show 1 ≤ 2^s from Nat.two_pow_pos s)
      nlinarith
    _ < 2^s * 2^s * m :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos s)) (by omega)
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left (2^s * 2^s) (show m ≤ (m-1)*2 by omega)
      nlinarith

open CodeTrellis

/-- Minimum width over all permutations of the labelled code. -/
theorem minimum_width (hs : 0 < s) :
    IsLeast (range (fun p : Label s m ≃ Fin (Fintype.card (Label s m)) =>
      orderWidth p.symm (dependencySpace (columns s m)))) (s+s) := by
  constructor
  · exact ⟨narrow s m,by
      dsimp only
      rw [← peak_eq]
      exact le_antisymm (narrow_le s m) (min_width s m hs _)⟩
  rintro _ ⟨p,rfl⟩
  dsimp only
  rw [← peak_eq]
  exact min_width s m hs p

/-- The comparison uses the decoder's candidate list lengths before feasibility
filtering, for arbitrary signed fees and an arbitrary storage layout. -/
theorem savings (hs : 0 < s) (k : ℕ) (hk : k * (4*s+2) < 2^s)
    (hm : m = 2^(2*(s+s)+3))
    (p layout : Label s m ≃ Fin (Fintype.card (Label s m)))
    (fee : Label s m → Bit → ℤ)
    (hp : orderWidth p.symm (dependencySpace (columns s m)) = s+s) :
    k * tests layout (columns s m) fee (List.ofFn (wide s m).symm) <
      tests layout (columns s m) fee (List.ofFn p.symm) := by
  rw [tests_eq,tests_eq,price_work,price_work]
  rw [← peak_eq] at hp
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left k (wide_bound s m))
    (gap s m k hk hm)) ((cover s m hs).heavy_bound p (copied s m) (heavy s m) hp.le)

theorem wide_width (hs : 0 < s) (hk : 1 * (4*s+2) < 2^s) (hm : m = 2^(2*(s+s)+3)) :
    orderWidth (wide s m).symm (dependencySpace (columns s m)) = s+s+1 := by
  have hu : orderWidth (wide s m).symm (dependencySpace (columns s m)) ≤ s+s+1 := by
    rw [← peak_eq,peak_iff]
    exact fun i _ => ambient_bound _ _ _ i
  have hl : s+s ≤ orderWidth (wide s m).symm (dependencySpace (columns s m)) :=
    (minimum_width s m hs).2 ⟨wide s m,rfl⟩
  by_contra h
  have := savings s m hs 1 hk hm (wide s m) (wide s m) (fun _ _ => 0) (by omega)
  rw [one_mul] at this
  exact (lt_irrefl _ this)

/-- For any factor, a single order of width one above minimum beats *every*
minimum-width order by more than that factor, uniformly in the symbol fees. -/
theorem unbounded_ratio (k : ℕ) :
    ∃ s m : ℕ, 0 < s ∧
      IsLeast (range (fun p : Label s m ≃ Fin (Fintype.card (Label s m)) =>
        orderWidth p.symm (dependencySpace (columns s m)))) (s+s) ∧
      orderWidth (wide s m).symm (dependencySpace (columns s m)) = s+s+1 ∧
      ∀ (p layout : Label s m ≃ Fin (Fintype.card (Label s m))) (fee : Label s m → Bit → ℤ),
        orderWidth p.symm (dependencySpace (columns s m)) = s+s →
        k * tests layout (columns s m) fee (List.ofFn (wide s m).symm) <
          tests layout (columns s m) fee (List.ofFn p.symm) := by
  obtain ⟨t,ht,hk⟩ := exponent (k+1)
  exact ⟨t,2^(2*(t+t)+3),ht,minimum_width _ _ ht,
    wide_width _ _ ht (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hk) rfl,
    savings _ _ ht k (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hk) rfl⟩

end Applications.Matroid.TrellisOrder.Planes

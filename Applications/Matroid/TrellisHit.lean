import Applications.Matroid.TrellisAvoid

/-! # Hitting pairs of hyperplanes while avoiding short sums -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud.Sparse
open FieldPlucker SyndromeDecoder Module Submodule Planes
open scoped Classical

variable {n d N : ℕ}

abbrev Pair (n : ℕ) := (Vec n →ₗ[Bit] Bit) × (Vec n →ₗ[Bit] Bit)
def Relevant (W : Space n) (p : Pair n) := ¬ W ≤ p.1.ker ∧ ¬ W ≤ p.2.ker
def Hit (x : Vec n) (p : Pair n) := x ∉ p.1.ker ∧ x ∉ p.2.ker

/-- At each step at most an eighth of the local space is forbidden. -/
def Room (W : Space n) (N d : ℕ) := 8 * (N+1)^d ≤ 2^finrank Bit W

private theorem average {X Y : Type} (A : Finset X) (B : Finset Y) (f : X → Y → Prop)
    (hb : B.Nonempty) (h : ∀ y ∈ B, 0 < (A.filter (fun x => f x y)).card ∧
      A.card ≤ 8 * (A.filter (fun x => f x y)).card) :
    ∃ x ∈ A, (B.filter fun y => ¬ f x y).card * 8 ≤ B.card * 7 := by
  obtain ⟨y,hy⟩ := hb
  have ha := (Finset.card_pos.mp (h y hy).1).mono (Finset.filter_subset _ _)
  by_contra! hn
  have he : ∑ x ∈ A, (B.filter (f x)).card =
      ∑ y ∈ B, (A.filter (fun x => f x y)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hl := Finset.sum_lt_sum_of_nonempty ha (f := fun x => 8 * (B.filter (f x)).card)
    (g := fun _ => B.card) (by
      intro x hx
      have := Finset.card_filter_add_card_filter_not (s := B) (f x)
      have := hn x hx
      omega)
  rw [← Finset.mul_sum,he,Finset.sum_const,smul_eq_mul] at hl
  have hu := Finset.sum_le_sum (s := B) (fun y hy => (h y hy).2)
  rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul,mul_comm B.card] at hu
  exact hl.not_ge hu

private theorem pool (W : Space n) (S : Finset (Vec n)) (h : Room W N d)
    (hs : S.card ≤ N) (p : Pair n) (hp : Relevant W p) :
    let A := (W : Set (Vec n)).toFinset \ sums S d
    0 < (A.filter (fun x => Hit x p)).card ∧ A.card ≤ 8 * (A.filter (fun x => Hit x p)).card := by
  intro A
  let B := {x : Vec n | x ∈ W ∧ Hit x p}.toFinset
  have hb : 2^(finrank Bit W - 2) ≤ B.card := by
    rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    exact outside_pair hp.1 hp.2
  have hw : A.card ≤ 2^finrank Bit W := by
    rw [← card_space,← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun _ hx => Set.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
  have hc : B \ sums S d ⊆ A.filter (fun x => Hit x p) := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx,hp⟩ := Set.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hx,hn⟩,hp⟩
  have ht := Finset.card_le_card hc
  have he := Finset.card_sdiff_add_card_inter B (sums S d)
  have hi := (Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := sums S d))).trans
    ((sums_card S d).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hs) _))
  have hg : 2^finrank Bit W ≤ 4*2^(finrank Bit W-2) := by
    rw [show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (finrank Bit W)
  change (B ∩ sums S d).card ≤ (N+1)^d at hi
  unfold Room at h
  omega

def length (n : ℕ) := 8*(2*(n+1)+1)

local instance formFintype (n : ℕ) : Fintype (Vec n →ₗ[Bit] Bit) :=
  Fintype.ofInjective (fun L => (L : Vec n → Bit)) DFunLike.coe_injective

private theorem enough (P : Finset (Pair n)) : P.card * 7^length n < 8^length n := by
  have hc : Fintype.card (Vec n →ₗ[Bit] Bit) = 2^(n+1) := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := Bit),
      Module.finrank_linearMap,Module.finrank_pi,Fintype.card_fin,finrank_self,mul_one]
    rw [Nat.card_eq_fintype_card,ZMod.card]
  have hp := Finset.card_le_univ P
  rw [Fintype.card_prod,hc,← pow_add,← two_mul] at hp
  unfold length
  rw [pow_mul 7,pow_mul 8]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hp
    (show 2^(2*(n+1)) < 2^(2*(n+1)+1) by rw [pow_succ]; have := Nat.two_pow_pos (2*(n+1)); omega))
    (by positivity)) ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem batch {W : Space n} {S : Finset (Vec n)} (hr : Room W N d) (hd : 1 ≤ d)
    (hs : Clean S d) (hc : S.card + length n ≤ N) :
    ∃ T : Finset (Vec n), S ⊆ T ∧ T.card ≤ S.card + length n ∧ Clean T d ∧
      (∀ x ∈ T, x ∈ S ∨ x ∈ W) ∧
      ∀ p, Relevant W p → ∃ x ∈ T, x ∉ S ∧ Hit x p := by
  let P := Finset.univ.filter (Relevant W)
  suffices ∀ j (Q : Finset (Pair n)), Q ⊆ P → Q.card * 7^j < 8^j →
      ∀ R : Finset (Vec n), Clean R d → R.card + j ≤ N →
      ∃ T : Finset (Vec n), R ⊆ T ∧ T.card ≤ R.card + j ∧ Clean T d ∧
        (∀ x ∈ T, x ∈ R ∨ x ∈ W) ∧ ∀ p ∈ Q, ∃ x ∈ T, x ∉ R ∧ Hit x p by
    obtain ⟨T,a,b,c,e,f⟩ := this _ P (by rfl) (enough P) S hs hc
    exact ⟨T,a,b,c,e,fun p hp => f p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)⟩
  intro j
  induction j with
  | zero =>
    intro Q _ hq R hR _
    simp only [pow_zero,mul_one] at hq
    exact ⟨R,by rfl,le_rfl,hR,fun _ h => Or.inl h,fun p hp =>
      False.elim ((Finset.card_pos.mpr ⟨p,hp⟩).not_ge (by omega))⟩
  | succ j ih =>
    intro Q hQ hq R hR hN
    rcases Q.eq_empty_or_nonempty with rfl|hn
    · exact ⟨R,by rfl,by omega,hR,fun _ h => Or.inl h,by simp⟩
    obtain ⟨x,hx,hm⟩ := average _ Q Hit hn (fun p hp =>
      pool W R hr (by omega) p (Finset.mem_filter.mp (hQ hp)).2)
    obtain ⟨hw,hx⟩ := Finset.mem_sdiff.mp hx
    have he := fresh hd hx
    have hb : (Q.filter fun p => ¬ Hit x p).card * 7^j < 8^j := by
      rw [pow_succ 7,pow_succ 8] at hq
      have := Nat.mul_le_mul_right (7^j) hm
      rw [mul_right_comm Q.card] at this
      rw [← mul_assoc] at hq
      rw [mul_right_comm] at this
      exact Nat.lt_of_mul_lt_mul_right (this.trans_lt hq)
    obtain ⟨T,a,b,c,e,f⟩ := ih _ ((Finset.filter_subset _ _).trans hQ) hb (insert x R)
      (hR.insert hx) (by rw [Finset.card_insert_of_notMem he]; omega)
    rw [Finset.card_insert_of_notMem he] at b
    refine ⟨T,(Finset.subset_insert _ _).trans a,by omega,c,?_,?_⟩
    · intro y hy
      rcases e y hy with h|h
      · rcases Finset.mem_insert.mp h with rfl|h
        · exact Or.inr (Set.mem_toFinset.mp hw)
        exact Or.inl h
      exact Or.inr h
    intro p hp
    by_cases h : Hit x p
    · exact ⟨x,a (Finset.mem_insert_self _ _),he,h⟩
    obtain ⟨y,hy,hy',hh⟩ := f p (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact ⟨y,hy,fun h => hy' (Finset.mem_insert_of_mem h),hh⟩

end Applications.Matroid.TrellisOrder.Cloud.Sparse

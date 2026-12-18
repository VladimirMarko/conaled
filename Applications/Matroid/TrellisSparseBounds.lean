import Applications.Matroid.TrellisSparse

/-! # An unbounded work ratio with growing distances on both sides -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud.Sparse
open FieldPlucker SyndromeDecoder Module Submodule Planes
open scoped Classical

variable {a s d : ℕ}

private theorem core_bound (hs : 4096 ≤ s) (hd : d ≤ s) :
    coreSize (s+s) d ≤ 176*s^2 := by
  have hl : length (s+s+(s+s)) ≤ 88*s := by unfold length; omega
  unfold coreSize
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hd hl)).trans (by ring_nf; exact le_rfl)

private theorem total_bound (hs : 4096 ≤ s) (hd : d ≤ s) :
    size (s+s) d (s^4) + 1 ≤ s^7 := by
  have hl : length (s+s+(s+s)) ≤ 88*s := by unfold length; omega
  have hs2 : s^2 ≤ s^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have ha := (core_bound hs hd).trans (Nat.mul_le_mul_left 176 hs2)
  have hb := Nat.mul_le_mul (show s+s+1 ≤ 3*s by omega) (Nat.mul_le_mul_left (s^4) hl)
  have hc := Nat.mul_le_mul_left (s^6) hs
  have hp : 0 < s^6 := by positivity
  unfold size
  nlinarith only [ha,hb,hc,hp]

private theorem saving (hs : 4096 ≤ s) (hd : d ≤ s) (he : s^9 ≤ 2^s) :
    s * wideCost s d (s^4) < (s^4-1) * (2 * 2^(s+s+(s+s))) := by
  let N := size (s+s) d (s^4)
  let B := coreSize (s+s) d
  have hn : s*N*2 ≤ 2^s := calc
    _ ≤ s*s^7*s := Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
      (total_bound hs hd))) (by omega)
    _ = s^9 := by ring
    _ ≤ _ := he
  have hb : 1 + 2*s*B < s^4 - 1 := by
    have h1 := Nat.mul_le_mul_left (2*s) (show B ≤ 176*s^2 from core_bound hs hd)
    have h2 := Nat.mul_le_mul_left (s^3) hs
    have hp : 0 < s^3 := by positivity
    have h3 : 1 + 2*s*B + 1 < s^4 := by nlinarith only [h1,h2,hp]
    omega
  let H := 2 * 2^(s+s+(s+s))
  have ht : s * (N * (2 * 2^(s+1+(s+s)))) ≤ H := calc
    _ = s*N*2 * (2 * 2^(s+(s+s))) := by
      rw [show s+1+(s+s) = s+(s+s)+1 by omega,pow_succ]
      ring
    _ ≤ 2^s * (2 * 2^(s+(s+s))) := Nat.mul_le_mul_right _ hn
    _ = H := by unfold H; rw [mul_left_comm,← pow_add,← add_assoc]
  change s * (N * _ + B * (2 * 2^(s+s+(s+s)+1))) < _ * H
  rw [mul_add,pow_succ 2 (s+s+(s+s))]
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hb (show 0 < H by unfold H; positivity))
  rw [add_mul,one_mul]
  exact Nat.add_le_add ht (by unfold H; exact le_of_eq (by ring))

private theorem exponential (ha : 12 ≤ a) : 10*a*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ]
    nlinarith

/-- At width 4s the optimum ratio exceeds s. The distance d can grow
as far as s divided by eight times its binary logarithm. -/
theorem sparse_gap (ha : 12 ≤ a) (hd : 2 ≤ d) (hsize : 8*a*d ≤ 2^a) :
    let s := 2^a
    ∃ S : Finset (Vec (s+s+(s+s))), S.card ≤ s^7 ∧ Gap (col S) (4*s) s ∧
      (∀ w ∈ dependencySpace (col S), w ≠ 0 → d < (Function.support w).ncard) ∧
      ∀ w ∈ codeDual (dependencySpace (col S)), w ≠ 0 → d ≤ (Function.support w).ncard := by
  intro s
  have hs : 4096 ≤ s := Nat.pow_le_pow_right (n := 2) (i := 12) (by decide) ha
  have hds : d ≤ s := (Nat.le_mul_of_pos_left d (show 0 < 8*a by omega)).trans hsize
  have hm : d ≤ s^4 := hds.trans (Nat.le_self_pow (by decide) _)
  have he : s^9 ≤ 2^s := by
    unfold s
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by nlinarith : a*9 ≤ 10*a*a) (exponential ha)
  have ht := total_bound hs hds
  have hr : 8 * (size (s+s) d (s^4) + 1)^d ≤ 2^(s+s) := calc
    _ ≤ 8 * (s^7)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = 2^(3+a*7*d) := by unfold s; rw [← pow_mul,← pow_mul,pow_add,mul_assoc a]; rfl
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have : 8*a*d ≤ s := hsize
      nlinarith
  obtain ⟨S,h⟩ := design (by omega) (by omega) hr
  have hc := h.covered hm
  refine ⟨S,h.count.trans ((Nat.le_succ _).trans ht),?_,fun _ hw hn => h.clean.weight hw hn,
    fun _ hw hn => hc.dual hw hn⟩
  rw [show 4*s = s+s+(s+s) by omega]
  apply gap_of_bounds _ (by omega) (saving hs hds he) h.narrow (h.wide (by omega)) rfl
  intro p hp
  have rigid := (h.localCover (by omega) (by omega)).rigid (by omega)
  exact ⟨(rigid.separate p (hc.backup hd) ((peak_iff _ _ _).mp le_rfl) hp).1,
    rigid.spread_bound p (hc.backup hd) (h.spread (by omega)) hp⟩

theorem unbounded (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)) (j : ℕ), k ≤ j ∧ Gap (col S) n j ∧
      (∀ w ∈ dependencySpace (col S), w ≠ 0 → d ≤ (Function.support w).ncard) ∧
      ∀ w ∈ codeDual (dependencySpace (col S)), w ≠ 0 → d ≤ (Function.support w).ncard := by
  let a := 12+d+k
  have ha : 12 ≤ a := by omega
  have he := exponential ha
  have hk : k ≤ 2^a := (show k ≤ 10*a*a by nlinarith [show k ≤ a by omega]).trans he
  obtain ⟨S,_,hg,hp,hq⟩ := sparse_gap ha (d := a) (by omega) ((by nlinarith : 8*a*a ≤ 10*a*a).trans he)
  rw [show 4*2^a = 2^a+2^a+(2^a+2^a) by omega] at hg
  exact ⟨_,S,_,hk,hg,fun w hw hn => (show d ≤ a by omega).trans (hp w hw hn).le,
    fun w hw hn => (show d ≤ a by omega).trans (hq w hw hn)⟩

end Applications.Matroid.TrellisOrder.Cloud.Sparse

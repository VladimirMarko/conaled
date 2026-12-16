import Applications.Matroid.BasisReachability

/-! # From two-replacement exchange to exchange along arbitrary basis paths -/

set_option autoImplicit false
set_option warningAsError true
open Set
namespace Applications.Matroid
variable {E : Type*}

/-- Exchange restricted to pairs with exactly two labels on each side
of the symmetric difference. -/
def LocalExchange (P : Set E → Prop) : Prop :=
  ∀ ⦃B D⦄, P B → P D → (B \ D).ncard = 2 → (D \ B).ncard = 2 →
    ∀ x ∈ B \ D, ∃ y ∈ D \ B, P (insert y (B \ {x}))

namespace LocalExchange
variable {P : Set E → Prop} {B D : Set E}

/-- Count steps from the front so a rerouted tail remains available
for induction even after its first edge changes. -/
private inductive Walk (P : Set E → Prop) (D : Set E) : ℕ → Set E → Prop
  | done (hd : P D) : Walk P D 0 D
  | step {n : ℕ} {B : Set E} (hb : P B) (a b : E) (ha : a ∈ B) (hb' : b ∉ B)
      (tail : Walk P D n (insert b (B \ {a}))) : Walk P D (n+1) B

private theorem Walk.start {n : ℕ} (w : Walk P D n B) : P B := by
  cases w with
  | done h => exact h
  | step h => exact h

private theorem walk_of_reverse (path : BasisPath P D B) : ∃ n, Walk P D n B := by
  induction path with
  | refl hd => exact ⟨0,.done hd⟩
  | @step C _ a b ha hb hn ih =>
    obtain ⟨n,w⟩ := ih
    refine ⟨n+1,.step hn b a (mem_insert _ _) (by simp [ne_of_mem_of_not_mem ha hb]) ?_⟩
    rw [insert_sdiff_self_of_notMem (fun h ↦ hb h.1), insert_sdiff_self_of_mem ha]
    exact w

/-- Reroute a walk to remove the prescribed label first. If the initial
addition misses the target, remove it immediately and shorten the walk.
Otherwise a second removal can move to the front by local exchange. -/
private theorem reroute (h : LocalExchange P) {n : ℕ} {B : Set E}
    (w : Walk P D n B) (x : E) (hx : x ∈ B \ D) :
    ∃ y ∈ D \ B, ∃ m < n, Walk P D m (insert y (B \ {x})) := by
  cases w with
  | done => exact (hx.2 hx.1).elim
  | @step k _ hb a b ha hnb tail =>
    by_cases hbd : b ∈ D
    case neg =>
      obtain ⟨z,⟨hz,hzn⟩,m,hm,wz⟩ := reroute h tail b ⟨mem_insert _ _,hbd⟩
      rw [insert_sdiff_self_of_notMem (fun u ↦ hnb u.1)] at wz
      have short : ∃ l < k+1, Walk P D l B := by
        by_cases he : z = a
        · subst z
          rw [insert_sdiff_self_of_mem ha] at wz
          exact ⟨m,by omega,wz⟩
        exact ⟨m+1,by omega,.step hb a z ha (fun hzB ↦ hzn (Or.inr ⟨hzB,he⟩)) wz⟩
      obtain ⟨l,hl,wl⟩ := short
      obtain ⟨y,hy,t,ht,wt⟩ := reroute h wl x hx
      exact ⟨y,hy,t,ht.trans hl,wt⟩
    by_cases hxa : x = a
    · subst x
      exact ⟨b,⟨hbd,hnb⟩,k,by omega,tail⟩
    obtain ⟨z,⟨hz,hzn⟩,m,hm,wz⟩ :=
      reroute h tail x ⟨Or.inr ⟨hx.1,hxa⟩,hx.2⟩
    have hxb := ne_of_mem_of_not_mem hx.1 hnb
    by_cases hza : z = a
    · subst z
      have he : insert a (insert b (B \ {a}) \ {x}) = insert b (B \ {x}) := by
        ext
        simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
        grind
      rw [he] at wz
      exact ⟨b,⟨hbd,hnb⟩,m,by omega,wz⟩
    have hzB : z ∉ B := fun hzB ↦ hzn (Or.inr ⟨hzB,hza⟩)
    have hzb : z ≠ b := fun he ↦ hzn (Or.inl he)
    have hd : insert z (insert b (B \ {a}) \ {x}) \ B = {z,b} := by
      ext
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      grind
    have hr : B \ insert z (insert b (B \ {a}) \ {x}) = {x,a} := by
      ext
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      have := hx.1
      grind
    obtain ⟨y,hy,hn⟩ := h hb wz.start (by rw [hr,ncard_pair hxa])
      (by rw [hd,ncard_pair hzb]) x
      ⟨hx.1,by simp [ne_of_mem_of_not_mem hx.1 hzB]⟩
    rw [hd] at hy
    rcases hy with rfl | hy
    · refine ⟨y,⟨hz,hzB⟩,m+1,by omega,.step hn a b (Or.inr ⟨ha,Ne.symm hxa⟩)
        (by simp [Ne.symm hzb,hnb]) ?_⟩
      convert wz using 1
      ext
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      grind
    · have he : y = b := hy
      subst y
      refine ⟨b,⟨hbd,hnb⟩,m+1,by omega,.step hn a z (Or.inr ⟨ha,Ne.symm hxa⟩)
        (by simp [hzb,hzB]) ?_⟩
      convert wz using 1
      ext
      simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff]
      grind
termination_by n
decreasing_by all_goals omega

theorem exchange (h : LocalExchange P) (path : BasisPath P B D)
    (x : E) (hx : x ∈ B \ D) : ∃ y ∈ D \ B, P (insert y (B \ {x})) := by
  obtain ⟨_,w⟩ := walk_of_reverse path.symm
  obtain ⟨y,hy,_,_,wy⟩ := reroute h w x hx
  exact ⟨y,hy,wy.start⟩

theorem component_exchange (h : LocalExchange P) (A : Set E) :
    _root_.Matroid.ExchangeProperty (BasisPath P A) := by
  intro B D hb hd x hx
  obtain ⟨y,hy,he⟩ := h.exchange (hb.symm.trans hd) x hx
  exact ⟨y,hy,hb.step x y hx.1 hy.2 he⟩

private theorem near (hb : P B) (hd : P D) (hf : B.Finite) (hg : D.Finite)
    (hc : B.ncard = D.ncard) (hle : (D \ B).ncard ≤ 1) : BasisPath P B D := by
  have he := (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hf hg).mp hc
  by_cases hz : (D \ B).ncard = 0
  · have hs : D ⊆ B := sdiff_eq_empty.mp ((ncard_eq_zero hg.sdiff).mp hz)
    rw [eq_of_subset_of_ncard_le hs hc.le hf]
    exact .refl hb
  obtain ⟨x,hx⟩ := ncard_eq_one.mp (show (B \ D).ncard = 1 by omega)
  obtain ⟨y,hy⟩ := ncard_eq_one.mp (show (D \ B).ncard = 1 by omega)
  have hxb : x ∈ B \ D := hx.symm ▸ mem_singleton x
  have hyd : y ∈ D \ B := hy.symm ▸ mem_singleton y
  have heq : insert y (B \ {x}) = D := by
    rw [← hx]
    ext z
    have hz := Set.ext_iff.mp hy z
    simp only [mem_insert_iff,mem_sdiff,mem_singleton_iff] at hz ⊢
    grind
  have path := (BasisPath.refl hb).step x y hxb.1 hyd.2 (heq.symm ▸ hd)
  rwa [heq] at path

/-- Distinct components of finite bases of the same size are separated
by at least three replacements. -/
theorem path_of_sdiff_le_two (h : LocalExchange P) (hb : P B) (hd : P D)
    (hf : B.Finite) (hg : D.Finite) (hc : B.ncard = D.ncard)
    (hle : (D \ B).ncard ≤ 2) : BasisPath P B D := by
  by_cases he : (D \ B).ncard = 2
  case neg => exact near hb hd hf hg hc (by omega)
  have hne : (B \ D).ncard = 2 :=
    ((ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff hf hg).mp hc).trans he
  have hex : (B \ D).Nonempty := by
    by_contra! hz
    simp [hz] at hne
  obtain ⟨a,ha⟩ := hex
  obtain ⟨b,hb',hn⟩ := h hb hd hne he a ha
  refine ((BasisPath.refl hb).step a b ha.1 hb'.2 hn).trans
    (near hn hd (hf.sdiff.insert _) hg ?_ ?_)
  · rw [ncard_insert_of_notMem (fun h ↦ hb'.2 h.1) hf.sdiff,
      ncard_sdiff_singleton_add_one ha.1 hf, hc]
  · have hs : D \ insert b (B \ {a}) = (D \ B) \ {b} := by
      ext z
      simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff]
      have := ha.2
      grind
    rw [hs,ncard_sdiff_singleton_of_mem hb',he]

end LocalExchange
end Applications.Matroid

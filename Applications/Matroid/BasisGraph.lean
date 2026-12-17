import Applications.Graphs.WalkPotential
import Applications.Matroid.BoundedRelations
import Applications.Matroid.ExchangeComponents
import Applications.Matroid.GreedyBasis

/-! # Integration on the basis graph of a finite-rank matroid

Vertices are sets, with nonbases isolated. This permits edge formulas
on ordinary sets without carrying dependent proofs through each exchange.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.BasisGraph
open Set Applications.Graphs.WalkPotential
variable {E G : Type*} {M : _root_.Matroid E} {A B C R : Set E}

def graph (M : _root_.Matroid E) : SimpleGraph (Set E) where
  Adj A B := M.IsBase A ∧ M.IsBase B ∧ ∃ x ∈ A, ∃ y ∉ A, B = insert y (A \ {x})
  symm := by
    constructor
    rintro A B ⟨ha,hb,x,hx,y,hy,rfl⟩
    refine ⟨hb,ha,y,mem_insert _ _,x,by grind,?_⟩
    ext; grind
  loopless := by
    constructor
    rintro A ⟨_,_,x,hx,y,hy,e⟩
    exact hy (e.symm ▸ mem_insert y (A \ {x}))

private theorem edge (ha : M.IsBase A) (hb : M.IsBase B) {x y : E}
    (hx : x ∈ A) (hy : y ∉ A) (e : B = insert y (A \ {x})) : (graph M).Adj A B :=
  ⟨ha,hb,x,hx,y,hy,e⟩

def level (R B : Set E) : ℕ := (R \ B).ncard

variable [M.RankFinite]

private theorem lower (hr : M.IsBase R) {x y : E} (hx : x ∈ B \ R) (hy : y ∈ R \ B) :
    level R (insert y (B \ {x})) < level R B :=
  PluckerCoordinates.gap_decreases hr.finite hx hy

private theorem outside (hr : M.IsBase R) (ha : M.IsBase A) (hb : M.IsBase B)
    (h : level R B < level R A) {x y : E}
    (e : B = insert y (A \ {x})) : x ∉ R ∧ y ∈ R := by
  have rev (X : Set E) (hX : M.IsBase X) : level R X = (X \ R).ncard := by
    simp only [level, ncard, hr.encard_sdiff_comm hX]
  constructor
  · rw [rev A ha, rev B hb] at h
    intro hxR
    exact h.not_ge (ncard_le_ncard (by grind) hb.finite.sdiff)
  · by_contra hyR
    exact h.not_ge (ncard_le_ncard (by grind) hr.finite.sdiff)

private theorem horizontal (hr : M.IsBase R) (e : (graph M).Adj A B)
    (h : level R A = level R B) :
    ∃ C, (graph M).Adj A C ∧ (graph M).Adj B C ∧ level R C < level R A := by
  obtain ⟨ha,hb,x,hx,y,hy,rfl⟩ := e
  by_cases hxr : x ∈ R
  · have hyr : y ∈ R := by
      by_contra hn
      have hrev : insert x (insert y (A \ {x}) \ {y}) = A := by ext; grind
      have lt := lower hr (B := insert y (A \ {x})) (R := R) (x := y) (y := x)
        ⟨mem_insert _ _,hn⟩ ⟨hxr,by grind⟩
      rw [hrev] at lt
      exact lt.ne h
    obtain ⟨z,hz,hc⟩ := exchange_into (I := R \ {y}) ha
      (by rw [insert_sdiff_self_of_mem hyr]; exact hr.indep) hy
    refine ⟨_,edge ha hc hz.1 hy rfl, edge hb hc (x := z) (y := x)
      (by grind) (by grind) (by ext; grind), lower hr ⟨hz.1,by grind⟩ ⟨hyr,hy⟩⟩
  · have hyr : y ∉ R := fun h' => (lower hr ⟨hx,hxr⟩ ⟨h',hy⟩).ne h.symm
    obtain ⟨z,hz,hc⟩ := ha.exchange hr ⟨hx,hxr⟩
    refine ⟨_,edge ha hc hx hz.2 rfl, edge hb hc (x := y) (y := z)
      (mem_insert _ _) (by grind) (by ext; grind),lower hr ⟨hx,hxr⟩ hz⟩

/-- Exchange between two lower neighbours gives either a crossed exchange
or a double exchange. Both give a common neighbour below the original peak. -/
private theorem peak (hr : M.IsBase R) (e : (graph M).Adj A B) (f : (graph M).Adj A C)
    (hb : level R B < level R A) (hc : level R C < level R A) :
    B = C ∨ (graph M).Adj B C ∨
      ∃ D, (graph M).Adj B D ∧ (graph M).Adj C D ∧ level R D < level R A := by
  obtain ⟨ha,hB,x,hx,y,hy,rfl⟩ := e
  obtain ⟨_,hC,z,hz,w,hw,rfl⟩ := f
  obtain ⟨hxr,hyr⟩ := outside hr ha hB hb rfl
  obtain ⟨hzr,hwr⟩ := outside hr ha hC hc rfl
  by_cases he : x = z
  · subst z
    by_cases h : y = w
    · exact .inl (by rw [h])
    exact .inr (.inl (edge hB hC (x := y) (y := w) (mem_insert _ _)
      (by grind) (by ext; grind)))
  by_cases h : y = w
  · subst w
    exact .inr (.inl (edge hB hC (x := z) (y := x) (by grind)
      (by grind) (by ext; grind)))
  obtain ⟨t,ht,hd⟩ := hB.exchange hC (e := z) (by grind)
  refine .inr (.inr ⟨_,edge hB hd (x := z) (by grind) ht.2 rfl, ?_⟩)
  have : t = x ∨ t = w := by grind
  rcases this with rfl | rfl
  · refine ⟨edge hC hd (x := w) (y := y) (mem_insert _ _) (by grind) (by ext; grind),?_⟩
    have eq : insert t (insert y (A \ {t}) \ {z}) = insert y (A \ {z}) := by ext; grind
    rw [eq]
    exact lower hr ⟨hz,hzr⟩ ⟨hyr,hy⟩
  · refine ⟨edge hC hd (x := x) (y := y) (by grind) (by grind) (by ext; grind),?_⟩
    exact lt_trans (lower hr ⟨by grind,hzr⟩ ⟨hwr,ht.2⟩) hb

/-- Distance from any fixed basis supplies the required local geometry. -/
theorem descent (hr : M.IsBase R) : Descent (graph M) (level R) where
  horizontal _ _ := horizontal hr
  peak _ _ _ := peak hr

variable [Group G] {w : Set E → Set E → G} {p q : Set E → G}

theorem exists_potential_iff (M : _root_.Matroid E) [M.RankFinite] (w : Set E → Set E → G) :
    (∃ p, Realizes (graph M) w p) ↔ Local (graph M) w := by
  obtain ⟨_,hr⟩ := M.exists_isBase
  exact (descent hr).exists_potential_iff w

/-- The single common multiplier acts on the left, even for noncommuting labels. -/
theorem unique (hp : Realizes (graph M) w p) (hq : Realizes (graph M) w q) :
    ∃ g : G, ∀ B, M.IsBase B → q B = g * p B := by
  obtain ⟨R,hr⟩ := M.exists_isBase
  refine ⟨q R * (p R)⁻¹, fun B hb => ?_⟩
  have h : q R * (p R)⁻¹ = q B * (p B)⁻¹ := by
    refine invariant_of_exchange M (P := fun A => q A * (p A)⁻¹) ?_ hr hb hr.finite
    intro A ha x hx y hy hc
    have e := edge ha hc hx hy rfl
    rw [← hp e, ← hq e, mul_inv_rev, mul_assoc, ← mul_assoc (w _ _), mul_inv_cancel, one_mul]
  rw [h, mul_assoc, inv_mul_cancel, mul_one]

theorem closed (h : Local (graph M) w) (path : (graph M).Walk B B) :
    transport w path = 1 := by
  obtain ⟨_,hr⟩ := M.exists_isBase
  exact (descent hr).closed h path

end Applications.Matroid.BasisGraph

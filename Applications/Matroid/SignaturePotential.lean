import Applications.Matroid.ExchangeSigns

/-! # Integrating abstract signatures over the basis graph -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Function Set Applications.Graphs.WalkPotential
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {M : _root_.Matroid E} {X Y : Set (E → F)} {r : ℕ} {L : BasisListing M r}
  {w : Set E → Set E → Fˣ} {A B C D : Set E} {x y z t : E}

/-- The label of an edge between the chosen basis tuples. -/
def SignedRatios (L : BasisListing M r) (Y : Set (E → F)) (w : Set E → Set E → Fˣ) : Prop :=
  ∀ ⦃A B x y⦄ (e : Exchange M A B x y), (w A B).val = L.sign F e * ratio M Y A x y

variable [Fintype E]
namespace SignaturePair
variable (p : SignaturePair M X Y)
include p

theorem labels_exist (L : BasisListing M r) : ∃ w, SignedRatios L Y w := by
  classical
  have aux (A B : Set E) : ∃ u : Fˣ, ∀ x y (e : Exchange M A B x y),
      u.val = L.sign F e * ratio M Y A x y := by
    by_cases h : ∃ x y, Exchange M A B x y
    · obtain ⟨x,y,e⟩ := h
      refine ⟨Units.mk0 _ (mul_ne_zero (L.sign_ne_zero F e) (p.ratio_ne_zero e)),?_⟩
      intro z t f
      obtain ⟨rfl,rfl⟩ := e.labels f
      rfl
    exact ⟨1,fun x y e => (h ⟨x,y,e⟩).elim⟩
  choose w hw using aux
  exact ⟨w,fun A B x y => hw A B x y⟩

theorem reverse (hw : SignedRatios L Y w) (e : Exchange M A B x y) :
    w A B * w B A = 1 := by
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  have ht := e.common_tail e.reverse (by rw [e.eq]; have := e.fresh; ext; grind)
  have hx : x ∈ support _ := hk.symm ▸ M.mem_fundCocircuit x A
  have hy : y ∈ support _ := hk.symm ▸ e.mem_cocircuit
  apply Units.ext
  rw [Units.val_mul,hw e,hw e.reverse,mul_mul_mul_comm,L.sign_reverse,one_mul,
    p.ratio_cocircuit e hv hk, p.ratio_cocircuit e.reverse hv (hk.trans ht),
    div_mul_div_cancel₀ hx, div_self hy, Units.val_one]

theorem triangle_tail (hw : SignedRatios L Y w) (e : Exchange M A B x y)
    (f : Exchange M B C y t) (g : Exchange M A C x t) :
    w A B * w B C = w A C := by
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  have ht := e.common_tail f (by rw [e.eq]; have := e.fresh; ext; grind)
  have hy : y ∈ support _ := hk.symm ▸ e.mem_cocircuit
  apply Units.ext
  rw [Units.val_mul,hw e,hw f,hw g,mul_mul_mul_comm,L.sign_tail F e f g,
    p.ratio_cocircuit e hv hk, p.ratio_cocircuit f hv (hk.trans ht),
    p.ratio_cocircuit g hv hk,mul_comm (_ / _),div_mul_div_cancel₀ hy]

theorem triangle_union (hw : SignedRatios L Y w) (e : Exchange M A B x y)
    (f : Exchange M B C z x) (g : Exchange M A C z y) :
    w A B * w B C = w A C := by
  obtain ⟨hu,hc⟩ := p.circuits.spec e.circuit
  have ht := e.common_union f (by rw [e.eq]; have := e.out; ext; grind)
  have hx : x ∈ support _ := hc.symm ▸ e.mem_circuit
  apply Units.ext
  rw [Units.val_mul,hw e,hw f,hw g,mul_mul_mul_comm,L.sign_union F e f g,
    p.ratio_circuit e hu hc, p.ratio_circuit f hu (hc.trans ht),
    p.ratio_circuit g hu hc,mul_mul_mul_comm Tract.epsilon _ Tract.epsilon,
    Tract.epsilon_mul_self,one_mul,mul_comm (_ / _),div_mul_div_cancel₀ hx,mul_assoc]

theorem triangle (hw : SignedRatios L Y w) (hab : (BasisGraph.graph M).Adj A B)
    (hbc : (BasisGraph.graph M).Adj B C) (hac : (BasisGraph.graph M).Adj A C) :
    w A B * w B C = w A C := by
  have hn := hbc.ne
  obtain ⟨ha,hb,x,hx,y,hy,rfl⟩ := hab
  obtain ⟨_,hc,z,hz,t,ht,rfl⟩ := hac
  have e : Exchange M A (insert y (A \ {x})) x y := ⟨ha,hb,hx,hy,rfl⟩
  have g : Exchange M A (insert t (A \ {z})) z t := ⟨ha,hc,hz,ht,rfl⟩
  by_cases he : x = z
  · subst z
    exact p.triangle_tail hw e ⟨hb,hc,mem_insert _ _,by grind,by ext; grind⟩ g
  by_cases hf : y = t
  · subst t
    exact p.triangle_union hw e ⟨hb,hc,by grind,by grind,by ext; grind⟩ g
  obtain ⟨_,_,a,_,b,_,h⟩ := hbc
  have h₁ := Set.ext_iff.mp h y
  have h₂ := Set.ext_iff.mp h z
  grind

omit p [Fintype E] in
private theorem disjoint_slots (e : Exchange M A B x y) (g : Exchange M A D z t)
    (hne : B ≠ D) (h : ¬(BasisGraph.graph M).Adj B D) : x ≠ z ∧ y ≠ t := by
  obtain ⟨_,hb,hx,hy,rfl⟩ := e
  obtain ⟨_,hd,hz,ht,rfl⟩ := g
  constructor
  · rintro rfl
    apply h
    exact ⟨hb,hd,y,mem_insert _ _,t,by grind,by ext; grind⟩
  · rintro rfl
    apply h
    exact ⟨hb,hd,z,by grind,x,by grind,by ext; grind⟩

omit p [Fintype E] in
private theorem opposite (e : Exchange M A B x y) (g : Exchange M A D z t)
    (hbc : (BasisGraph.graph M).Adj B C) (hdc : (BasisGraph.graph M).Adj D C)
    (hna : A ≠ C) (ha : ¬(BasisGraph.graph M).Adj A C)
    (hnb : B ≠ D) (hb : ¬(BasisGraph.graph M).Adj B D) : Exchange M B C z t := by
  obtain ⟨hx,hy⟩ := disjoint_slots e g hnb hb
  obtain ⟨hB,hC,u,hu,v,hv,h⟩ := hbc
  obtain ⟨hD,_,a,ha',b,hb',h'⟩ := hdc
  have f : Exchange M B C u v := ⟨hB,hC,hu,hv,h⟩
  have k : Exchange M D C a b := ⟨hD,hC,ha',hb',h'⟩
  obtain ⟨hyu,hxv⟩ := disjoint_slots e.reverse f hna ha
  obtain ⟨hta,hzb⟩ := disjoint_slots g.reverse k hna ha
  have hz' := g.reverse.fresh
  have ht := g.reverse.out
  have hzB : z ∈ B := by rw [e.eq]; exact Or.inr ⟨g.out,Ne.symm hx⟩
  have htB : t ∉ B := by rw [e.eq]; have := g.fresh; grind
  have h₁ := Set.ext_iff.mp h z
  have h₂ := Set.ext_iff.mp h t
  have h₃ := Set.ext_iff.mp h' z
  have h₄ := Set.ext_iff.mp h' t
  have he : z = u ∧ t = v := by grind
  rw [he.1, he.2]
  exact f

private theorem centered (hw : SignedRatios L Y w)
    (e : Exchange M A B x y) (f : Exchange M B C z t) (g : Exchange M A D z t)
    (k : Exchange M D C x y) (hj : M.IsBase (insert y (A \ {z}))) :
    w A B * w B C = w A D * w D C := by
  let J := insert y (A \ {z})
  have a : Exchange M A J z y := ⟨e.source,hj,g.out,e.fresh,rfl⟩
  have hx := e.out
  have hz := g.out
  have hy := e.fresh
  have ht := g.fresh
  have hxz := f.out
  rw [e.eq] at hxz
  have hyt := f.fresh
  rw [e.eq] at hyt
  have b : Exchange M B J z x := by
    refine ⟨e.target,hj,f.out,e.reverse.fresh,?_⟩
    rw [e.eq]; unfold J; ext; grind
  have d : Exchange M D J t y := by
    refine ⟨g.target,hj,g.reverse.out,k.fresh,?_⟩
    rw [g.eq]; unfold J; ext; grind
  have c : Exchange M J C x t := by
    refine ⟨hj,f.target,b.reverse.out,by unfold J; grind,?_⟩
    rw [f.eq,e.eq]; unfold J; ext; grind
  rw [← p.triangle hw b.adj c.adj f.adj, ← p.triangle hw d.adj c.adj k.adj,
    ← mul_assoc, ← mul_assoc, p.triangle hw e.adj b.adj a.adj, p.triangle hw g.adj d.adj a.adj]

private theorem parallel_ratio (e : Exchange M A B x y) (g : Exchange M A D z t)
    (k : Exchange M D C x y) (hj : ¬ M.IsBase (insert y (A \ {z}))) :
    ratio M Y A x y = ratio M Y D x y := by
  have hz : z ∉ M.fundCircuit y A := by
    rw [e.source.indep.mem_fundCircuit_iff (by rw [e.source.closure_eq]
                                               exact e.target.subset_ground e.reverse.out) e.fresh]
    rw [insert_sdiff_singleton_comm (ne_of_mem_of_not_mem g.out e.fresh).symm] at hj
    exact fun h => hj (e.source.exchange_isBase_of_indep' g.out e.fresh h)
  have h : M.fundCircuit y A = M.fundCircuit y D := by
    apply e.circuit.eq_fundCircuit_of_subset g.target.indep
    rw [g.eq]
    intro u hu
    have := M.fundCircuit_subset_insert y A hu
    grind
  obtain ⟨hu,hc⟩ := p.circuits.spec e.circuit
  rw [p.ratio_circuit e hu hc,p.ratio_circuit k hu (hc.trans h)]

theorem square (hw : SignedRatios L Y w) (hab : (BasisGraph.graph M).Adj A B)
    (hbc : (BasisGraph.graph M).Adj B C) (had : (BasisGraph.graph M).Adj A D)
    (hdc : (BasisGraph.graph M).Adj D C) (hna : A ≠ C) (hnb : B ≠ D)
    (ha : ¬(BasisGraph.graph M).Adj A C) (hb : ¬(BasisGraph.graph M).Adj B D) :
    w A B * w B C = w A D * w D C := by
  obtain ⟨hA,hB,x,hx,y,hy,he⟩ := hab
  obtain ⟨_,hD,z,hz,t,ht,hg⟩ := had
  have e : Exchange M A B x y := ⟨hA,hB,hx,hy,he⟩
  have g : Exchange M A D z t := ⟨hA,hD,hz,ht,hg⟩
  have f := opposite e g hbc hdc hna ha hnb hb
  have k := opposite g e hdc hbc hna ha hnb.symm (fun h => hb h.symm)
  by_cases hj : M.IsBase (insert y (A \ {z}))
  · exact p.centered hw e f g k hj
  by_cases hi : M.IsBase (insert t (A \ {x}))
  · exact (p.centered hw g k e f hi).symm
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hw e,hw f,hw g,hw k,mul_mul_mul_comm,
    L.sign_square F e f g k,p.parallel_ratio e g k hj,p.parallel_ratio g e f hi,
    mul_mul_mul_comm (L.sign F g) (ratio _ _ _ _ _),mul_comm (ratio M Y D x y)]

theorem local_laws (hw : SignedRatios L Y w) : Local (BasisGraph.graph M) w where
  reverse _ _ h := by
    obtain ⟨ha,hb,x,hx,y,hy,he⟩ := h
    exact p.reverse hw (x := x) (y := y) ⟨ha,hb,hx,hy,he⟩
  triangle _ _ _ := p.triangle hw
  square _ _ _ _ := p.square hw

end SignaturePair

/-- Values on listed bases. No condition is imposed on nonbases. -/
def IsPotential (L : BasisListing M r) (Y : Set (E → F)) (q : Set E → Fˣ) : Prop :=
  ∀ ⦃A B x y⦄ (e : Exchange M A B x y),
    (q B).val = (q A).val * (L.sign F e * ratio M Y A x y)

omit [Fintype E] in
theorem SignedRatios.realizes_iff (hw : SignedRatios L Y w) (q : Set E → Fˣ) :
    Realizes (BasisGraph.graph M) w q ↔ IsPotential L Y q := by
  constructor
  · intro h A B x y e
    rw [← h e.adj,Units.val_mul,hw e]
  · intro h A B hab
    obtain ⟨ha,hb,x,hx,y,hy,he⟩ := hab
    have e : Exchange M A B x y := ⟨ha,hb,hx,hy,he⟩
    apply Units.ext
    rw [Units.val_mul,hw e,h e]

theorem SignaturePair.exists_potential (p : SignaturePair M X Y) (L : BasisListing M r) :
    ∃ q, IsPotential L Y q := by
  obtain ⟨w,hw⟩ := p.labels_exist L
  obtain ⟨q,hq⟩ := (BasisGraph.exists_potential_iff M w).mpr (p.local_laws hw)
  exact ⟨q,(hw.realizes_iff q).mp hq⟩

omit [Fintype E] in
theorem IsPotential.unique {q q' : Set E → Fˣ} (h : IsPotential L Y q)
    (h' : IsPotential L Y q') : ∃ g : Fˣ, ∀ B, M.IsBase B → q' B = g * q B := by
  obtain ⟨R,hR⟩ := M.exists_isBase
  have : M.RankFinite := hR.rankFinite_of_finite (L.image hR ▸ finite_range (L.tuple R))
  let w := fun A B => (q A)⁻¹ * q B
  have hw : SignedRatios L Y w := by
    intro A B x y e
    unfold w
    rw [Units.val_mul,h e,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  exact BasisGraph.unique ((hw.realizes_iff q).mpr h) ((hw.realizes_iff q').mpr h')

end Applications.Matroid

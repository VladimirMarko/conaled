import Applications.Matroid.ListedCoordinates

/-! # Recovering signatures before imposing Plücker relations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Set Function FieldPlucker PluckerCoordinates SignedComplement
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} {M : _root_.Matroid E} {X Y : Set (E → F)} {p : PluckerCoordinates F E r}

/-- Only legal basis exchanges need to be checked. The support forces
all other entries in each replacement chart. -/
structure HasRatios (M : _root_.Matroid E) (Y : Set (E → F)) (p : PluckerCoordinates F E r) :
    Prop where
  bases : ∀ A, M.IsBase A ↔ p.IsBase A
  exchange : ∀ ⦃b⦄, p b ≠ 0 → ∀ (i : Fin r) ⦃B y⦄, Exchange M (range b) B (b i) y →
    ∀ ⦃v⦄, v ∈ Y → support v = M.fundCocircuit (b i) (range b) →
      replacementChart p b y i = v y / v (b i)

namespace HasRatios
variable (h : HasRatios M Y p)
include h

theorem chart (hg : M.E = univ) {b : Fin r → E} (hb : p b ≠ 0) (i : Fin r)
    {v : E → F} (hv : v ∈ Y) (hk : support v = M.fundCocircuit (b i) (range b)) (y : E) :
    replacementChart p b y i = v y / v (b i) := by
  have ha := (h.bases _).mpr ((p.isBase_range b).mpr hb)
  by_cases he : y = b i
  · subst y
    have hx : b i ∈ support v := hk.symm ▸ M.mem_fundCocircuit _ _
    simp [replacementChart_basis p hb,div_self (show v (b i) ≠ 0 from hx)]
  by_cases hy : y ∈ M.fundCocircuit (b i) (range b)
  · have hf := (M.fundCocircuit_subset_insert_compl _ _ hy |>.resolve_left he).2
    have hc : y ∈ M.closure (range b) := by rw [ha.closure_eq,hg]; trivial
    rw [ha.mem_fundCocircuit_iff_mem_fundCircuit,ha.indep.mem_fundCircuit_iff hc hf] at hy
    have ht := ha.exchange_isBase_of_indep' (mem_range_self i) hf hy
    exact h.exchange hb i ⟨ha,ht,mem_range_self i,hf,(insert_sdiff_singleton_comm he _).symm⟩ hv hk
  have hz : replacementChart p b y i = 0 := by
    by_contra hn
    exact hy ((replacementChart_support_of_bases hg h.bases hb i).subset hn)
  have hz' : v y = 0 := by
    by_contra hn
    exact hy (hk.subset hn)
  rw [hz,hz',zero_div]

theorem cocircuits (hg : M.E = univ) (sig : IsSignature M.IsCocircuit Y) :
    p.cocircuitVectors = Y := by
  have incl : p.cocircuitVectors ⊆ Y := by
    rintro _ ⟨b,hb,i,u,rfl⟩
    have ha := (h.bases _).mpr ((p.isBase_range b).mpr hb)
    obtain ⟨hv,hk⟩ := sig.spec (_root_.Matroid.fundCocircuit_isCocircuit (mem_range_self i) ha)
    have hn : b i ∈ support _ := hk.symm ▸ M.mem_fundCocircuit _ _
    apply sig.scale _ _ u
    simp_rw [h.chart hg hb i hv hk,div_eq_mul_inv]
    convert sig.scale _ hv (Units.mk0 _ hn)⁻¹ using 1
    funext y
    exact mul_comm _ _
  refine Subset.antisymm incl fun v hv => ?_
  have hs := (sig.supports _).mp (mem_image_of_mem support hv)
  obtain ⟨w,hw,he⟩ := (cocircuitVectors_support_of_bases hg h.bases _).mpr hs
  obtain ⟨u,rfl⟩ := sig.proportional _ hv _ (incl hw) he.symm
  obtain ⟨b,hb,i,a,rfl⟩ := hw
  exact ⟨b,hb,i,u * a,by simp [mul_assoc]⟩

end HasRatios

theorem Exchange.complement {A B : Set E} {x y : E} (e : Exchange M✶ A B x y)
    (hg : M.E = univ) : Exchange M Aᶜ Bᶜ y x := by
  have h (C : Set E) (hc : M✶.IsBase C) : M.IsBase Cᶜ := by
    simpa [hg,sdiff_eq] using (_root_.Matroid.dual_isBase_iff'.mp hc).1
  refine ⟨h _ e.source,h _ e.target,e.fresh,not_not.mpr e.out,?_⟩
  rw [e.eq]
  ext
  have := e.out
  have := e.fresh
  grind

namespace SignaturePair
variable [Fintype E] (S : SignaturePair M X Y)
include S

theorem hasRatios (L : BasisListing M r) {q : Set E → Fˣ} (h : IsPotential L Y q) :
    HasRatios M Y (L.coordinates q) where
  bases A := (L.coordinates_isBase q A).symm
  exchange _ hb i _ _ e _ hv hk :=
    (h.replacement_ratio hb i e).trans (S.ratio_cocircuit e hv hk)

theorem complement (a : (Fin r ⊕ Fin s) ≃ E) (hg : M.E = univ) (h : HasRatios M Y p) :
    HasRatios M✶ X (p.signedComplement a) where
  bases A := by
    rw [signedComplement_isBase,← h.bases,_root_.Matroid.dual_isBase_iff' ]
    simp [hg,sdiff_eq]
  exchange := by
    intro c hc j B y e u hu hk
    obtain ⟨d,rfl⟩ := complete_right a ((p.signedComplement a).injective_of_ne_zero hc)
    have f := e.complement hg
    rw [← range_left d] at f
    obtain ⟨i,rfl⟩ := f.out
    have hb : p (d ∘ Sum.inl) ≠ 0 := (p.isBase_range _).mp ((h.bases _).mp f.source)
    rw [_root_.Matroid.fundCocircuit,_root_.Matroid.dual_dual,hg,sdiff_eq,univ_inter,
      ← range_left d] at hk
    obtain ⟨hv,hd⟩ := S.cocircuits.spec f.cocircuit
    have he := (h.exchange hb i f hv hd).trans (S.ratio_eq f hu hv hk hd)
    change replacementChart _ _ ((d ∘ Sum.inl) i) j = _
    unfold replacementChart at he ⊢
    rw [signedComplement_update p a d i j,he,← mul_assoc,Tract.epsilon_mul_self,one_mul]

theorem families (a : (Fin r ⊕ Fin s) ≃ E) (hg : M.E = univ) (h : HasRatios M Y p) :
    p.circuitVectors a = X ∧ p.cocircuitVectors = Y := by
  have hs : IsSignature M✶.IsCocircuit X := by
    exact ⟨fun C => (S.circuits.supports C).trans _root_.Matroid.dual_isCocircuit_iff.symm,
      S.circuits.scale,S.circuits.proportional⟩
  exact ⟨(S.complement a hg h).cocircuits hg hs,h.cocircuits hg S.cocircuits⟩

theorem exists_ratios (hr : M.eRank.toNat = r) : ∃ p : PluckerCoordinates F E r, HasRatios M Y p := by
  subst r
  obtain ⟨L⟩ := BasisListing.exists_listing M
  obtain ⟨q,hq⟩ := S.exists_potential L
  exact ⟨L.coordinates q,S.hasRatios L hq⟩

end SignaturePair

namespace HasRatios
variable (h : HasRatios M Y p)
include h

omit h in
theorem of_weak [Finite E] (hp : p.Weak) :
    HasRatios (p.native hp) p.cocircuitVectors p where
  bases := p.native_isBase hp
  exchange b hb i _ y _ v hv hk := by
    have he := cocircuit_ratio hp (replacement_mem hb i) hv
      ((replacementChart_support hp hb i).trans hk.symm) (e := b i)
      (by simp [mem_support,replacementChart_basis p hb]) y
    simpa [replacementChart_basis p hb] using he

theorem exchangeProperty : _root_.Matroid.ExchangeProperty p.IsBase := by
  rw [← show M.IsBase = p.IsBase from funext fun A => propext (h.bases A)]
  exact M.isBase_exchange

/-- Projective uniqueness already holds at the two-label stage.
The coordinate systems may have used different basis listings. -/
theorem unique (hg : M.E = univ) (sig : IsSignature M.IsCocircuit Y)
    {q : PluckerCoordinates F E r} (k : HasRatios M Y q) : p.ScalarEquivalent q := by
  have hs (b) : p b ≠ 0 ↔ q b ≠ 0 := by
    rw [← p.isBase_range,← q.isBase_range,← h.bases,← k.bases]
  refine (scalarEquivalent_iff_ratios h.exchangeProperty).mpr ⟨hs,?_⟩
  intro b hb i y
  have ha := (h.bases _).mpr ((p.isBase_range b).mpr hb)
  obtain ⟨hv,hk⟩ := sig.spec (_root_.Matroid.fundCocircuit_isCocircuit (mem_range_self i) ha)
  exact (h.chart hg hb i hv hk y).trans (k.chart hg ((hs b).mp hb) i hv hk y).symm

theorem native [Finite E] (hg : M.E = univ) (hp : p.Weak) : p.native hp = M := by
  apply _root_.Matroid.ext_isBase
  · rw [native_ground,hg]
  intro B _
  rw [native_isBase,h.bases]

end HasRatios

namespace SignaturePair
variable [Fintype E] (S : SignaturePair M X Y)
  (a : (Fin r ⊕ Fin s) ≃ E) (hg : M.E = univ)
include S hg

theorem bounded (h : HasRatios M Y p) {m : ℕ} (ho : OrthogonalUpTo X Y m)
    (a : (Fin r ⊕ Fin s) ≃ E) : p.Bounded m := by
  obtain ⟨hx,hy⟩ := S.families a hg h
  apply bounded_of_orthogonal a
  rwa [hx,hy]

include a in
theorem weak_iff (h : HasRatios M Y p) : p.Weak ↔ OrthogonalUpTo X Y 3 := by
  constructor
  · intro hp
    obtain ⟨hx,hy⟩ := S.families a hg h
    rw [← hx,← hy]
    exact weak_orthogonal a hp
  · intro ho
    exact ⟨h.exchangeProperty,p.bounded_three_iff.mp (S.bounded hg h ho a)⟩

include a in
theorem strong_iff (h : HasRatios M Y p) : p.Strong ↔
    ∀ x ∈ X, ∀ y ∈ Y, NullFamily (fun i => x i * y i) := by
  suffices aux : p.Weak → (p.Strong ↔ ∀ x ∈ X, ∀ y ∈ Y, NullFamily (fun i => x i * y i)) by
    exact ⟨fun hp => (aux hp.weak).mp hp,fun ho =>
      (aux ((S.weak_iff a hg h).mpr fun x hx y hy _ => ho x hx y hy)).mpr ho⟩
  intro hp
  obtain ⟨hx,hy⟩ := S.families a hg h
  rw [strong_iff_orthogonal a hp,hx,hy]

theorem recover_weak (hr : M.eRank.toNat = r) (ho : OrthogonalUpTo X Y 3) :
    ∃ p : PluckerCoordinates F E r, ∃ hp : p.Weak,
      p.native hp = M ∧ p.cocircuitVectors = Y ∧ p.circuitVectors a = X := by
  obtain ⟨p,h⟩ := S.exists_ratios hr
  have hp := (S.weak_iff a hg h).mpr ho
  obtain ⟨hx,hy⟩ := S.families a hg h
  exact ⟨p,hp,h.native hg hp,hy,hx⟩

end SignaturePair
end Applications.Matroid

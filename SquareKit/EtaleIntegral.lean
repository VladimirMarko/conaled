import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Integration by countable bisections, with all arrows retained. -/
noncomputable section
namespace SquareKit.EtaleIntegral
open MeasureTheory Set Function
open scoped ENNReal
variable {P X Y : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {a : P → X} {b : P → Y} {μ : Measure X} {ν : Measure Y}

/-- A disjoint countable atlas. Each piece retains its own points even
when both anchor images agree with those of another piece. -/
structure Charts (a : P → X) (b : P → Y) where
  I : Type
  countable : Countable I
  label : P → I
  left : ∀ i, MeasurableEmbedding (fun p : {p // label p = i} => a p)
  right : ∀ i, MeasurableEmbedding (fun p : {p // label p = i} => b p)

abbrev Piece {I : Type} (l : P → I) (i : I) := {p // l p = i}

def Charts.Compatible (C : Charts a b) (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ i, μ.comap (fun p : Piece C.label i => a p) = ν.comap (fun p : Piece C.label i => b p)

/-- Count actual fibers, including different arrows with the same endpoints. -/
def total (a : P → X) (w : P → ℝ≥0∞) (x : X) :=
  ∑' p : {p // x = a p}, w p

private theorem expand {I : Type} (l : P → I)
    (e : ∀ i, MeasurableEmbedding (fun p : Piece l i => a p))
    (w : P → ℝ≥0∞) (x : X) :
    total a w x = ∑' i, extend (fun p : Piece l i => a p) (fun p => w p) 0 x := by
  let f := fun i => extend (fun p : Piece l i => a p) (fun p => w p) 0 x
  let j : {p // x = a p} → I := fun p => l p
  have inj : Injective j := by
    intro p q h
    apply Subtype.ext
    have eq := (e (l q)).injective (a₁ := ⟨p.val,h⟩)
      (a₂ := ⟨q.val,rfl⟩) (p.property.symm.trans q.property)
    exact congrArg (fun p : Piece l (l q) => p.val) eq
  have hs : support f ⊆ range j := by
    intro i hi
    by_cases h : ∃ p : Piece l i, a p = x
    · obtain ⟨p,hp⟩ := h
      exact ⟨⟨p,hp.symm⟩,p.property⟩
    · exact (hi (extend_apply' _ _ _ h)).elim
  refine Eq.trans ?_ (inj.tsum_eq hs)
  apply tsum_congr
  intro p
  exact ((congrArg (extend (fun z : Piece l (j p) => a z) (fun z => w z) 0) p.property).trans
    ((e (j p)).injective.extend_apply _ _ ⟨p,rfl⟩)).symm

private theorem on_piece {D : Type} [MeasurableSpace D] {g : D → X}
    (hg : MeasurableEmbedding g) (w : D → ℝ≥0∞) (μ : Measure X) :
    (∫⁻ x, extend g w 0 x ∂μ) = ∫⁻ p, w p ∂μ.comap g := by
  have he : (range g).indicator (extend g w 0) = extend g w 0 := by
    ext x
    by_cases h : x ∈ range g
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, extend_apply' _ _ _ h]
      rfl
  rw [← he, lintegral_indicator hg.measurableSet_range, ← hg.map_comap,
    hg.lintegral_map]
  simp only [hg.injective.extend_apply]

private theorem split_total {I : Type} [Countable I] (l : P → I)
    (e : ∀ i, MeasurableEmbedding (fun p : Piece l i => a p))
    {w : P → ℝ≥0∞} (hw : Measurable w) (μ : Measure X) :
    (∫⁻ x, total a w x ∂μ) =
      ∑' i, ∫⁻ p : Piece l i, w p ∂μ.comap (fun p => a p.val) := by
  simp_rw [expand l e w]
  refine (lintegral_tsum (f := fun i => extend (fun p : Piece l i => a p)
    (fun p => w p) 0) (fun i => ((e i).measurable_extend
    (hw.comp measurable_subtype_coe) measurable_const).aemeasurable)).trans ?_
  exact tsum_congr fun i => on_piece (e i) _ _

theorem exchange (C : Charts a b) (h : C.Compatible μ ν)
    {w : P → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, total a w x ∂μ) = ∫⁻ y, total b w y ∂ν := by
  let _ := C.countable
  rw [split_total C.label C.left hw, split_total C.label C.right hw]
  apply tsum_congr
  intro i
  rw [h i]

/-- The counting pullback is a genuine measure even when an anchor is
globally many-to-one. -/
def pull {I : Type} (l : P → I)
    (a : P → X) (μ : Measure X) : Measure P :=
  Measure.sum fun i => (μ.comap (fun p : Piece l i => a p.val)).map Subtype.val

theorem pull_lintegral {I : Type} [Countable I] (l : P → I)
    (e : ∀ i, MeasurableEmbedding (fun p : Piece l i => a p))
    {w : P → ℝ≥0∞} (hw : Measurable w) (μ : Measure X) :
    (∫⁻ p, w p ∂pull l a μ) = ∫⁻ x, total a w x ∂μ := by
  rw [pull, lintegral_sum_measure, split_total l e hw]
  exact tsum_congr fun i => lintegral_map hw measurable_subtype_coe

/-- Changing a disjoint chart partition does not change the pullback. -/
theorem pull_independent {I J : Type} [Countable I] [Countable J] (l : P → I) (k : P → J)
    (el : ∀ i, MeasurableEmbedding (fun p : Piece l i => a p))
    (ek : ∀ j, MeasurableEmbedding (fun p : Piece k j => a p)) (μ : Measure X) :
    pull l a μ = pull k a μ := by
  apply Measure.ext_of_lintegral
  intro w hw
  rw [pull_lintegral _ el hw, pull_lintegral _ ek hw]

theorem pull_eq (C : Charts a b) (h : C.Compatible μ ν) :
    pull C.label a μ = pull C.label b ν := by
  let _ := C.countable
  apply Measure.ext_of_lintegral
  intro w hw
  rw [pull_lintegral _ C.left hw, pull_lintegral _ C.right hw, exchange C h hw]

theorem Charts.descend (C : Charts a b) (surj : Surjective a)
    {Z : Type*} [MeasurableSpace Z] {f : X → Z} (h : Measurable (f ∘ a)) :
    Measurable f := by
  let _ := C.countable
  intro s hs
  have eq : f ⁻¹' s = ⋃ i, (fun p : Piece C.label i => a p.val) ''
      ((f ∘ a ∘ Subtype.val) ⁻¹' s) := by
    ext x
    constructor
    · obtain ⟨p,rfl⟩ := surj x
      exact fun hp => mem_iUnion.mpr ⟨C.label p, ⟨p,rfl⟩, hp, rfl⟩
    · intro hx
      obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
      exact hp
  rw [eq]
  exact MeasurableSet.iUnion fun i => (C.left i).measurableSet_image'
    ((h.comp measurable_subtype_coe) hs)

theorem pull_apply {I : Type} [Countable I] (l : P → I)
    (e : ∀ i, MeasurableEmbedding (fun p : Piece l i => a p))
    (μ : Measure X) {s : Set P} (hs : MeasurableSet s) (hi : InjOn a s)
    (hm : MeasurableSet (a '' s)) : pull l a μ s = μ (a '' s) := by
  rw [← lintegral_indicator_one hs, pull_lintegral l e (w := s.indicator 1) (measurable_one.indicator hs),
    ← lintegral_indicator_one hm]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ a '' s
  · rw [indicator_of_mem hx]
    obtain ⟨p,hp,rfl⟩ := hx
    rw [total, tsum_eq_single (⟨p,rfl⟩ : {q // a p = a q}), indicator_of_mem hp]
    · rfl
    · exact fun q hq => indicator_of_notMem
        (fun h => hq (Subtype.ext (hi h hp q.property.symm))) _
  · rw [indicator_of_notMem hx, total]
    refine Eq.trans (tsum_congr ?_) tsum_zero
    exact fun q => indicator_of_notMem (fun h => hx ⟨q,h,q.property.symm⟩) _

/-- Normalization on the opposite end of a span. For source and target
this is the sum of target weights over all outgoing arrows. -/
def Normalized (a : P → X) (b : P → Y) (c : Y → ℝ≥0∞) :=
  ∀ x, total a (c ∘ b) x = 1

variable {c : X → ℝ≥0∞} {d : Y → ℝ≥0∞}

/-- Two measurable cutoffs produce the same mass on matching observables. -/
theorem compare_lintegral (C : Charts a b) (h : C.Compatible μ ν)
    (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d)
    (nc : Normalized b a c) (nd : Normalized a b d)
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (matchObs : ∀ p, f (a p) = g (b p)) :
    (∫⁻ x, f x ∂μ.withDensity c) = ∫⁻ y, g y ∂ν.withDensity d := by
  let w := fun p => (c (a p) * f (a p)) * d (b p)
  have hw : Measurable w := ((hc.comp ha).mul (hf.comp ha)).mul (hd.comp hb)
  rw [lintegral_withDensity_eq_lintegral_mul μ hc hf,
    lintegral_withDensity_eq_lintegral_mul ν hd hg]
  refine Eq.trans ?_ ((exchange C h hw).trans ?_)
  · apply lintegral_congr
    intro x
    calc
      _ = (c x * f x) * total a (d ∘ b) x := by rw [nd x, mul_one]; rfl
      _ = _ := by
        rw [total, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun p => by simp only [w, comp_apply, p.property]
  · apply lintegral_congr
    intro y
    calc
      _ = total b (c ∘ a) y * (d y * g y) := by
        rw [total, total, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun p => by
          simp only [w, comp_apply, matchObs, p.property]
          ac_rfl
      _ = _ := by rw [nc y, one_mul]; rfl

/-- Equality of observable laws handles signed integrals without any
subtraction of infinite nonnegative integrals. -/
theorem compare_map (C : Charts a b) (h : C.Compatible μ ν)
    (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d)
    (nc : Normalized b a c) (nd : Normalized a b d)
    {Z : Type*} [MeasurableSpace Z] {f : X → Z} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) (matchObs : ∀ p, f (a p) = g (b p)) :
    (μ.withDensity c).map f = (ν.withDensity d).map g := by
  apply Measure.ext_of_lintegral
  intro k hk
  rw [lintegral_map hk hf, lintegral_map hk hg]
  exact compare_lintegral C h ha hb hc hd nc nd (hk.comp hf) (hk.comp hg)
    (fun p => congrArg k (matchObs p))

theorem real_of_map {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : μ.map f = ν.map g) :
    (Integrable f μ ↔ Integrable g ν) ∧
    (Integrable f μ → (∫ x, f x ∂μ) = ∫ y, g y ∂ν) := by
  have hi := integrable_map_measure (measurable_id (α := ℝ)).aestronglyMeasurable
    (hf.aemeasurable (μ := μ))
  have he := integral_map (hf.aemeasurable (μ := μ)) (measurable_id (α := ℝ)).aestronglyMeasurable
  rw [h] at hi he
  exact ⟨hi.symm.trans (integrable_map_measure measurable_id.aestronglyMeasurable hg.aemeasurable),
    fun _ => he.symm.trans (integral_map hg.aemeasurable measurable_id.aestronglyMeasurable)⟩

omit [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y] in
/-- Principal actions reindex the sum by anchored arrows, with no choice
of a distinguished arrow in each stabilizer. -/
theorem normalized_of_unique {A : Type} {s t : A → Y} (nd : Normalized s t d)
    (surj : Surjective a) (act : ∀ p : P, {u // b p = s u} → P)
    (inv : ∀ p u, a (act p u) = a p)
    (anchor : ∀ p u, b (act p u) = t u.val)
    (uniq : ∀ q p, a q = a p → ∃! u, act p u = q) : Normalized a b d := by
  intro x
  obtain ⟨p,rfl⟩ := surj x
  let m : {u // b p = s u} → {q // a p = a q} := fun u => ⟨act p u, (inv p u).symm⟩
  have bij : Bijective m := by
    constructor
    · intro u v e
      exact (uniq (act p v) p (inv p v)).unique (congrArg Subtype.val e) rfl
    · intro q
      obtain ⟨u,hu,_⟩ := uniq q p q.property.symm
      exact ⟨u,Subtype.ext hu⟩
  rw [total, ← (Equiv.ofBijective m bij).tsum_eq]
  refine Eq.trans (tsum_congr ?_) (nd (b p))
  intro u
  exact congrArg d (anchor p u)

section Local
variable [TopologicalSpace P]

/-- On a neighborhood on which both anchors are injective, the two
densities give the same mass to corresponding Borel subsets. -/
def Local (a : P → X) (b : P → Y) (μ : Measure X) (ν : Measure Y) :=
  ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ InjOn a U ∧ InjOn b U ∧
    ∀ s ⊆ U, MeasurableSet s → μ (a '' s) = ν (b '' s)

/-- The two anchors locally pull back the same density on the total space. -/
def Pulls (a : P → X) (μ : Measure X) (ρ : Measure P) :=
  ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ InjOn a U ∧
    ∀ s ⊆ U, MeasurableSet s → μ (a '' s) = ρ s

theorem local_of_pulls {ρ : Measure P} (ha : Pulls a μ ρ) (hb : Pulls b ν ρ) :
    Local a b μ ν := by
  intro p
  obtain ⟨u,hu,pu,au,ma⟩ := ha p
  obtain ⟨v,hv,pv,bv,mb⟩ := hb p
  exact ⟨u ∩ v, hu.inter hv, ⟨pu,pv⟩, au.mono inter_subset_left, bv.mono inter_subset_right,
    fun s h hs => (ma s (h.trans inter_subset_left) hs).trans
      (mb s (h.trans inter_subset_right) hs).symm⟩

open TopologicalSpace
variable [OpensMeasurableSpace P] [SecondCountableTopology P] [StandardBorelSpace P]
  [MeasurableSpace.CountablySeparated X] [MeasurableSpace.CountablySeparated Y]

/-- Disjointify a countable subcover before summing. In particular no
finite bound on the number of sheets or compact support is needed. -/
theorem Local.charts (h : Local a b μ ν) (ha : Measurable a) (hb : Measurable b) :
    ∃ C : Charts a b, C.Compatible μ ν := by
  choose U ho hu ia ib hm using h
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable U ho
  have hc : (insert ∅ (U '' t) : Set (Set P)).Countable := (ht.image U).insert _
  obtain ⟨s,hs⟩ := hc.exists_eq_range (insert_nonempty _ _)
  have cover : ⋃ n, s n = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro p
    have hp : p ∈ ⋃ q ∈ t, U q := by rw [he]; exact mem_iUnion.mpr ⟨p,hu p⟩
    obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp hp
    obtain ⟨n,en⟩ := (show U q ∈ range s by
      rw [← hs]; exact mem_insert_of_mem _ ⟨q,hq,rfl⟩)
    exact ⟨n, en.symm ▸ hpq⟩
  have good (n : ℕ) : MeasurableSet (s n) ∧ InjOn a (s n) ∧ InjOn b (s n) ∧
      ∀ r ⊆ s n, MeasurableSet r → μ (a '' r) = ν (b '' r) := by
    have hn : s n ∈ insert ∅ (U '' t) := hs.symm ▸ mem_range_self n
    rcases hn with e | ⟨q,_,e⟩
    · rw [e]
      simp
    · rw [← e]
      exact ⟨(ho q).measurableSet,ia q,ib q,hm q⟩
  rw [← iUnion_disjointed] at cover
  choose l hl using iUnion_eq_univ_iff.mp cover
  have piece (i : ℕ) : {p | l p = i} = disjointed s i := by
    ext p
    exact ⟨fun e => (show l p = i from e) ▸ hl p, fun hp =>
      show l p = i from by_contra fun ne =>
        disjoint_left.mp (disjoint_disjointed s ne) (hl p) hp⟩
  have mp (i : ℕ) : MeasurableSet {p | l p = i} :=
    (piece i).symm ▸ MeasurableSet.disjointed (fun j => (good j).1) i
  have sub (i : ℕ) : {p | l p = i} ⊆ s i := (piece i).symm ▸ disjointed_le s i
  have emb {Z : Type} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
      (f : P → Z) (hf : Measurable f) (i : ℕ) (hi : InjOn f (s i)) :
      MeasurableEmbedding (fun p : Piece l i => f p) := by
    refine ⟨fun p q e => Subtype.ext (hi (sub i p.property) (sub i q.property) e),
      hf.comp measurable_subtype_coe, ?_⟩
    intro r hr
    rw [show (fun p : Piece l i => f p) = f ∘ Subtype.val by rfl, image_comp]
    exact ((MeasurableEmbedding.subtype_coe (mp i)).measurableSet_image' hr).image_of_measurable_injOn
      hf (hi.mono (image_subset_iff.mpr fun p _ => sub i p.property))
  let C : Charts a b := ⟨ℕ, inferInstance, l, fun i => emb a ha i (good i).2.1,
    fun i => emb b hb i (good i).2.2.1⟩
  refine ⟨C, ?_⟩
  intro i
  ext r hr
  rw [(C.left i).comap_apply, (C.right i).comap_apply]
  have eq := (good i).2.2.2 (Subtype.val '' r)
    (image_subset_iff.mpr fun p _ => sub i p.property)
    ((MeasurableEmbedding.subtype_coe (mp i)).measurableSet_image' hr)
  rw [image_image, image_image] at eq
  exact eq


omit [MeasurableSpace.CountablySeparated Y] in
/-- Recover the base density from its local pullback by a normalized
weight. This reconstructs the unweighted measure before orbit integration. -/
theorem Pulls.recover
    {ρ : Measure P} (h : Pulls a μ ρ) (ha : Measurable a) (hb : Measurable b)
    (hd : Measurable d) (nd : Normalized a b d) :
    (ρ.withDensity (d ∘ b)).map a = μ := by
  have hi : Pulls id ρ ρ := fun p => ⟨univ, isOpen_univ, mem_univ p, injective_id.injOn,
    fun s _ _ => by rw [image_id]⟩
  obtain ⟨C,hC⟩ := (local_of_pulls hi h).charts measurable_id ha
  apply Measure.ext_of_lintegral
  intro f hf
  have hw := (hd.comp hb).mul (hf.comp ha)
  rw [lintegral_map hf ha, lintegral_withDensity_eq_lintegral_mul (g := fun p => f (a p)) _ (hd.comp hb) (hf.comp ha)]
  refine Eq.trans ?_ ((exchange C hC hw).trans ?_)
  · apply lintegral_congr
    intro p
    rw [total, tsum_eq_single (⟨p,rfl⟩ : {q // p = id q})]
    · rfl
    · exact fun q hq => (hq (Subtype.ext q.property.symm)).elim
  · apply lintegral_congr
    intro x
    calc
      _ = total a (d ∘ b) x * f x := by
        rw [total, total, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun p => by simp only [Pi.mul_apply,comp_apply,p.property]
      _ = _ := by rw [nd x, one_mul]

end Local
end SquareKit.EtaleIntegral

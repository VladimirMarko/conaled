import SquareKit.NativeMoritaIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import SquareKit.SmoothEtalePullbackSheets

/-! Two overlapping intervals with a single and a double counting test. -/
open MeasureTheory Set Topology SquareKit SquareKit.EtaleIntegral
open scoped ENNReal
noncomputable section
namespace Examples.IntervalAtlas

def U : Bool → Set ℝ
  | false => Ioo 0 2
  | true => Ioo 1 3

theorem cover : U false ∪ U true = Ioo 0 3 := by
  ext x
  simp only [mem_union, U, mem_Ioo]
  constructor
  · rintro (h|h) <;> constructor <;> linarith
  · intro h
    by_cases hx : x < 2
    · exact Or.inl ⟨h.1,hx⟩
    · exact Or.inr ⟨by linarith,h.2⟩

def domain := {p : Bool × ℝ | p.2 ∈ U p.1}
abbrev X := ↥domain
def base (p : X) : ℝ := p.val.2
def label (p : X) := p.val.1

theorem domain_open : IsOpen domain := by
  rw [show domain = ⋃ i : Bool, {i} ×ˢ U i by ext; simp [domain]]
  exact isOpen_iUnion fun i => (isOpen_discrete _).prod (by cases i <;> exact isOpen_Ioo)

local instance : PolishSpace X := domain_open.polishSpace

theorem continuous_base : Continuous base := continuous_snd.comp continuous_subtype_val
theorem continuous_label : Continuous label := continuous_fst.comp continuous_subtype_val

theorem sheet_open (i : Bool) : IsOpen {x | label x = i} :=
  (isOpen_discrete {i}).preimage continuous_label

theorem sheet_inj (i : Bool) : InjOn base {x | label x = i} :=
  fun _ hx _ hy e => Subtype.ext (Prod.ext ((show label _ = i from hx).trans (Eq.symm hy)) e)

theorem sheet (i : Bool) : IsOpenEmbedding (fun p : Piece label i => base p) :=
  .of_continuous_injective_isOpenMap (continuous_base.comp continuous_subtype_val)
    (fun p q e => Subtype.ext (sheet_inj i p.property q.property e))
    ((isOpenMap_snd.domRestrict domain_open).domRestrict (sheet_open i))

theorem etale : IsLocalHomeomorph base :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun p =>
    ⟨_, (sheet_open (label p)).mem_nhds rfl, sheet _⟩

abbrev Arrow := SmoothTransversePullback.Pullback base base

def atlas : SmoothNativeGroupoid.Operations X Arrow where
  source p := p.val.1
  target p := p.val.2
  unit x := ⟨(x,x),rfl⟩
  inverse p := ⟨p.val.swap,p.property.symm⟩
  composition p := ⟨(p.val.1.val.1,p.val.2.val.2),
    p.val.1.property.trans ((congrArg base p.property).trans p.val.2.property)⟩

instance : atlas.Laws where
  unit_source _ := rfl
  unit_target _ := rfl
  inverse_source _ := rfl
  inverse_target _ := rfl
  comp_source _ _ _ := rfl
  comp_target _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  assoc _ _ _ _ _ := rfl

theorem relation_closed : IsClosed {p : X × X | base p.1 = base p.2} :=
  isClosed_eq (continuous_base.comp continuous_fst) (continuous_base.comp continuous_snd)

local instance : PolishSpace Arrow := relation_closed.polishSpace

theorem proper : IsProperMap (fun p => (atlas.source p, atlas.target p)) :=
  (IsClosedEmbedding.subtypeVal relation_closed).isProperMap

theorem source_etale : IsLocalHomeomorph atlas.source :=
  SmoothEtalePullback.first_isLocalHomeomorph continuous_base etale

theorem target_etale : IsLocalHomeomorph atlas.target := by
  have hc : Continuous atlas.inverse :=
    (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
  let e : Arrow ≃ₜ Arrow := ⟨⟨atlas.inverse,atlas.inverse,fun _ => rfl,fun _ => rfl⟩,hc,hc⟩
  exact source_etale.comp e.isLocalHomeomorph

def μ := pull label base volume

theorem mass {s : Set X} (hs : MeasurableSet s) (hi : InjOn base s) :
    μ s = volume (base '' s) :=
  pull_apply label (fun i => (sheet i).measurableEmbedding) _ hs hi
    (hs.image_of_measurable_injOn continuous_base.measurable hi)

theorem invariant : Local atlas.source atlas.target μ μ := by
  intro p
  let i := label (atlas.source p)
  let j := label (atlas.target p)
  let S := atlas.source ⁻¹' {x | label x = i} ∩ atlas.target ⁻¹' {x | label x = j}
  have h : InjOn (base ∘ atlas.source) S := by
    intro a ha b hb e
    exact Subtype.ext (Prod.ext (sheet_inj i ha.1 hb.1 e)
      (sheet_inj j ha.2 hb.2 (a.property.symm.trans (e.trans b.property))))
  have s : InjOn atlas.source S := fun _ ha _ hb e => h ha hb (congrArg base e)
  have t : InjOn atlas.target S := fun a ha b hb e =>
    h ha hb (a.property.trans ((congrArg base e).trans b.property.symm))
  have ms := source_etale.continuous
  have mt := target_etale.continuous
  refine ⟨S, ((sheet_open i).preimage ms).inter ((sheet_open j).preimage mt), ⟨rfl,rfl⟩,s,t,?_⟩
  intro r hr mr
  rw [mass (mr.image_of_measurable_injOn ms.measurable (s.mono hr))
      ((sheet_inj i).mono (image_subset_iff.mpr fun _ hx => (hr hx).1)),
    mass (mr.image_of_measurable_injOn mt.measurable (t.mono hr))
      ((sheet_inj j).mono (image_subset_iff.mpr fun _ hx => (hr hx).2)),
    image_image, image_image]
  exact congrArg volume (image_congr fun a _ => a.property)

open Classical in
def prefer (i : Bool) (x : ℝ) := if x ∈ U i then i else !i

def selected (i : Bool) := {p | label p = prefer i (base p)}
def weight (i : Bool) : X → ℝ≥0∞ := (selected i).indicator 1

theorem selected_measurable (i : Bool) : MeasurableSet (selected i) := by
  have h : Measurable (prefer i) :=
    Measurable.ite (show MeasurableSet (U i) by cases i <;> exact measurableSet_Ioo)
      measurable_const measurable_const
  exact measurableSet_eq_fun continuous_label.measurable (h.comp continuous_base.measurable)

theorem selected_inj (i : Bool) : InjOn base (selected i) := by
  intro p hp q hq e
  exact Subtype.ext (Prod.ext ((show label p = prefer i (base p) from hp).trans
    ((congrArg (prefer i) e).trans (Eq.symm hq))) e)

theorem inside (x : X) : base x ∈ Ioo (0 : ℝ) 3 := by
  rw [← cover]
  have hx : base x ∈ U (label x) := x.property
  cases e : label x <;> rw [e] at hx
  · exact Or.inl hx
  · exact Or.inr hx

theorem lift_exists (i : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 3) :
    ∃ p ∈ selected i, base p = x := by
  rw [← cover] at hx
  have h : x ∈ U (prefer i x) := by
    unfold prefer
    split
    · assumption
    · cases i <;> simp_all
  exact ⟨⟨(prefer i x,x),h⟩,rfl,rfl⟩

theorem cutoff (i : Bool) : Cutoff atlas (weight i) := by
  refine ⟨measurable_one.indicator (selected_measurable i), ?_⟩
  intro x
  obtain ⟨p,hp,ep⟩ := lift_exists i (inside x)
  let a : {u // x = atlas.source u} := ⟨⟨(x,p),ep.symm⟩,rfl⟩
  rw [total, tsum_eq_single a]
  · exact indicator_of_mem hp (1 : X → ℝ≥0∞)
  intro b hb
  apply indicator_of_notMem
  intro h
  exact hb (Subtype.ext (Subtype.ext (Prod.ext b.property.symm (selected_inj i h hp
    (b.val.property.symm.trans ((congrArg base b.property.symm).trans ep.symm))))))

theorem distinct : weight false ≠ weight true := by
  let p : X := ⟨(false,3/2), by change (3:ℝ)/2 ∈ U false; norm_num [U]⟩
  have hf : p ∈ selected false := by norm_num [selected, label, base, p, prefer, U]
  have ht : p ∉ selected true := by norm_num [selected, label, base, p, prefer, U]
  intro e
  have eq := congrFun e p
  rw [weight, weight, indicator_of_mem hf, indicator_of_notMem ht] at eq
  exact one_ne_zero eq

/-- Exact equality on Borel sets. The points 1 and 2 have one lift each. -/
theorem ordinary (i : Bool) :
    (μ.withDensity (weight i)).map base = volume.restrict (Ioo 0 3) := by
  ext s hs
  have hm := selected_measurable i
  have hp := continuous_base.measurable hs
  rw [weight, withDensity_indicator hm, withDensity_one, Measure.map_apply continuous_base.measurable hs,
    Measure.restrict_apply hp, Measure.restrict_apply hs,
    mass (hp.inter hm) ((selected_inj i).mono inter_subset_right)]
  congr 1
  ext x
  constructor
  · rintro ⟨p,⟨h,_⟩,rfl⟩
    exact ⟨h,inside p⟩
  · rintro ⟨h,hx⟩
    obtain ⟨p,hp,rfl⟩ := lift_exists i hx
    exact ⟨p,⟨h,hp⟩,rfl⟩

theorem any_cutoff {c : X → ℝ≥0∞} (hc : Cutoff atlas c) :
    (μ.withDensity c).map base = volume.restrict (Ioo 0 3) :=
  (cutoff_map invariant source_etale.continuous.measurable target_etale.continuous.measurable
    hc (cutoff false) continuous_base.measurable (fun u => u.property)).trans (ordinary false)

theorem signed {c : X → ℝ≥0∞} (hc : Cutoff atlas c) {f : ℝ → ℝ} (hf : Measurable f) :
    (Integrable (f ∘ base) (μ.withDensity c) ↔ IntegrableOn f (Ioo 0 3)) ∧
    (Integrable (f ∘ base) (μ.withDensity c) →
      (∫ x, f (base x) ∂μ.withDensity c) = ∫ x in Ioo (0 : ℝ) 3, f x) :=
  real_of_map (hf.comp continuous_base.measurable) hf (by
    rw [← Measure.map_map hf continuous_base.measurable, any_cutoff hc])

def test := Ioo (5/4 : ℝ) (7/4)

theorem overlap : closure test ⊆ U false ∩ U true := by
  rw [test, closure_Ioo (by norm_num : (5:ℝ)/4 ≠ 7/4)]
  intro x hx
  simp only [mem_Icc] at hx
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem doubled :
    0 < volume test ∧ μ (base ⁻¹' test) = volume test + volume test ∧
      volume test < μ (base ⁻¹' test) := by
  have h : MeasurableSet test := measurableSet_Ioo
  have hp : 0 < volume test := by rw [test, Real.volume_Ioo, ENNReal.ofReal_pos]; norm_num
  let S (i : Bool) := base ⁻¹' test ∩ {x | label x = i}
  have hs (i) : MeasurableSet (S i) :=
    (continuous_base.measurable h).inter (sheet_open i).measurableSet
  have m (i) : μ (S i) = volume test := by
    rw [mass (hs i) ((sheet_inj i).mono inter_subset_right)]
    congr 1
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
    · intro hx
      have hx' := overlap (subset_closure hx)
      have hu : x ∈ U i := by cases i; exact hx'.1; exact hx'.2
      exact ⟨⟨(i,x),hu⟩, ⟨hx,rfl⟩, rfl⟩
  have e : base ⁻¹' test = S false ∪ S true := by ext p; cases e : label p <;> simp [S,e]
  have d : Disjoint (S false) (S true) := by
    exact disjoint_left.mpr fun _ h k => Bool.false_ne_true
      ((show label _ = false from h.2).symm.trans k.2)
  rw [e, measure_union d (hs true), m, m]
  exact ⟨hp,rfl, ENNReal.lt_add_right (by rw [test,Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    hp.ne'⟩

/-- The indicator supported inside the overlap has the same positive
integral for every cutoff. Dropping the cutoff doubles it. -/
theorem test_integral {c : X → ℝ≥0∞} (hc : Cutoff atlas c) :
    let w := (base ⁻¹' test).indicator (1 : X → ℝ≥0∞)
    0 < (∫⁻ x, w x ∂μ.withDensity c) ∧
      (∫⁻ x, w x ∂μ) = 2 * (∫⁻ x, w x ∂μ.withDensity c) := by
  have ht : MeasurableSet test := measurableSet_Ioo
  have sub : test ⊆ Ioo (0 : ℝ) 3 := by
    rw [← cover]
    exact fun _ h => Or.inl (overlap (subset_closure h)).1
  dsimp only
  rw [lintegral_indicator_one (continuous_base.measurable ht),
    lintegral_indicator_one (continuous_base.measurable ht),
    ← Measure.map_apply continuous_base.measurable ht, any_cutoff hc,
    Measure.restrict_apply ht, inter_eq_self_of_subset_left sub, two_mul]
  exact ⟨doubled.1, doubled.2.1⟩

end Examples.IntervalAtlas

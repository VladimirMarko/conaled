import SquareKit.EtaleIntegral
import SquareKit.SmoothNativeBibundleTensorUnits

/-! Cutoff independence and integration through native étale biprincipal bibundles. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.EtaleIntegral
open MeasureTheory TopologicalSpace ManifoldRealization SmoothNativeGroupoid
open SmoothNativeBibundle SmoothNativeBibundle.Tensor
open scoped Manifold ContDiff ENNReal

section Arrows
variable {X A : Type} [MeasurableSpace X] {G : Operations X A} {c d : X → ℝ≥0∞}

/-- Normalization sums over arrows, including loops acting trivially. -/
structure Cutoff (G : Operations X A) (c : X → ℝ≥0∞) : Prop where
  measurable : Measurable c
  outgoing : Normalized G.source G.target c

theorem Cutoff.incoming [G.Laws] (hc : Cutoff G c) : Normalized G.target G.source c := by
  intro x
  let e : {u // x = G.source u} ≃ {u // x = G.target u} :=
    { toFun := fun u => ⟨G.inverse u, u.property.trans (Operations.Laws.inverse_target _).symm⟩
      invFun := fun u => ⟨G.inverse u, u.property.trans (Operations.Laws.inverse_source _).symm⟩
      left_inv := fun u => Subtype.ext (G.inverse_involutive u)
      right_inv := fun u => Subtype.ext (G.inverse_involutive u) }
  rw [total, ← e.tsum_eq]
  refine Eq.trans (tsum_congr ?_) (hc.outgoing x)
  intro u
  exact congrArg c (Operations.Laws.inverse_source (G := G) u.val)

variable [G.Laws] [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  [SecondCountableTopology A] [StandardBorelSpace A] [MeasurableSpace.CountablySeparated X]
  {μ : Measure X}

/-- The law of every invariant observable is independent of the cutoff. -/
theorem cutoff_map (h : Local G.source G.target μ μ)
    (hs : Measurable G.source) (ht : Measurable G.target)
    (hc : Cutoff G c) (hd : Cutoff G d)
    {Z : Type*} [MeasurableSpace Z] {f : X → Z}
    (hf : Measurable f) (hi : ∀ u, f (G.source u) = f (G.target u)) :
    (μ.withDensity c).map f = (μ.withDensity d).map f := by
  obtain ⟨C,hC⟩ := h.charts hs ht
  exact compare_map C hC hs ht hc.measurable hd.measurable hc.incoming hd.outgoing hf hf hi

theorem cutoff_lintegral (h : Local G.source G.target μ μ)
    (hs : Measurable G.source) (ht : Measurable G.target)
    (hc : Cutoff G c) (hd : Cutoff G d)
    {f : X → ℝ≥0∞} (hf : Measurable f) (hi : ∀ u, f (G.source u) = f (G.target u)) :
    (∫⁻ x, f x ∂μ.withDensity c) = ∫⁻ x, f x ∂μ.withDensity d := by
  obtain ⟨C,hC⟩ := h.charts hs ht
  exact compare_lintegral C hC hs ht hc.measurable hd.measurable hc.incoming hd.outgoing hf hf hi

theorem cutoff_integral (h : Local G.source G.target μ μ)
    (hs : Measurable G.source) (ht : Measurable G.target)
    (hc : Cutoff G c) (hd : Cutoff G d)
    {f : X → ℝ} (hf : Measurable f) (hi : ∀ u, f (G.source u) = f (G.target u)) :
    (Integrable f (μ.withDensity c) ↔ Integrable f (μ.withDensity d)) ∧
    (Integrable f (μ.withDensity c) →
      (∫ x, f x ∂μ.withDensity c) = ∫ x, f x ∂μ.withDensity d) :=
  real_of_map hf hf (cutoff_map h hs ht hc hd hf hi)

end Arrows

variable {m n k : ℕ} {B C O A V W E F : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace V] [ChartedSpace (Space k) V] [IsManifold (modelWithCorners k) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space k) W] [IsManifold (modelWithCorners k) ∞ W]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space n) F] [IsManifold (modelWithCorners n) ∞ F]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (K : Operations V W) [K.Laws] (SK : K.Geometry (n := k))
  (P : Bibundle (E := E) G SG H SH) (Q : Bibundle (E := F) H SH K SK)

variable {G SG H SH K SK} {Z : Type*}

/-- Matching observables descend through the actual balanced quotient. -/
theorem tensor_agree {f : B → Z} {g : O → Z} {l : V → Z}
    (p : ∀ e, f (P.right.projection e) = g (P.right.anchor e))
    (q : ∀ t, g (Q.right.projection t) = l (Q.right.anchor t)) :
    ∀ z, f ((recovered G SG H SH K SK P Q).right.projection z) =
      l ((recovered G SG H SH K SK P Q).right.anchor z) := by
  intro z
  obtain ⟨w,rfl⟩ := quotientMap_surjective G SG H SH K SK P Q z
  rw [quotientMap_anchor, ← Function.comp_apply (f := (recovered G SG H SH K SK P Q).right.projection),
    quotientMap_projection]
  exact (p w.val.1).trans ((congrArg g w.property).trans (q w.val.2))

theorem identity_agree {f g : B → Z} (inv : ∀ u, g (G.source u) = g (G.target u)) :
    (∀ p, f ((identity G SG).right.projection p) = g ((identity G SG).right.anchor p)) ↔
      f = g := by
  constructor
  · intro h
    funext x
    simpa only [identityUnit_projection, identityUnit_anchor] using h (identityUnit G SG x)
  rintro rfl p
  let R := (identity G SG).right
  let b := R.projection p
  obtain ⟨u,hu,_⟩ := R.unique_arrows p (identityUnit G SG b) (identityUnit_projection G SG b).symm
  have h := R.act_anchor ⟨(identityUnit G SG b,u.val),u.property⟩
  rw [hu] at h
  exact (congrArg f ((identityUnit_anchor G SG b).symm.trans u.property)).trans
    ((inv u.val).symm.trans (congrArg f h.symm))

variable [MeasurableSpace Z]
  [MeasurableSpace B] [MeasurableSpace O] {c : B → ℝ≥0∞} {d : O → ℝ≥0∞}

section Comparison
omit [IsManifold (modelWithCorners m) ∞ B]
  [IsManifold (modelWithCorners m) ∞ C]
  [IsManifold (modelWithCorners n) ∞ O]
  [IsManifold (modelWithCorners n) ∞ A]
  [IsManifold (modelWithCorners m) ∞ E]

omit [MeasurableSpace B] in
theorem right_normalized (hd : Cutoff H d) :
    Normalized P.right.projection P.right.anchor d :=
  normalized_of_unique hd.incoming P.right.projection_surjective
    (fun p u => P.right.act ⟨(p,u.val),u.property⟩)
    (fun _ _ => P.right.invariant _) (fun _ _ => P.right.act_anchor _) P.right.unique_arrows

omit [MeasurableSpace O] in
theorem left_normalized (hP : P.LeftPrincipal) (hc : Cutoff G c) :
    Normalized P.right.anchor P.right.projection c :=
  normalized_of_unique hc.outgoing hP.anchor_surjective
    (fun p u => P.left.act ⟨(p,u.val),u.property⟩)
    (fun _ _ => P.left.anchor _) (fun _ _ => P.left.projection _) hP.unique_arrows

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  [BorelSpace B] [BorelSpace O] [MeasurableSpace.CountablySeparated B]
  [MeasurableSpace.CountablySeparated O] {μ : Measure B} {ν : Measure O}

/-- Both densities pull back to the same measure on the bibundle. -/
theorem bibundle_map (hP : P.LeftPrincipal) {ρ : Measure E}
    (ha : Pulls P.right.projection μ ρ) (hb : Pulls P.right.anchor ν ρ)
    (hc : Cutoff G c) (hd : Cutoff H d)
    {f : B → Z} {g : O → Z} (hf : Measurable f) (hg : Measurable g)
    (agree : ∀ p, f (P.right.projection p) = g (P.right.anchor p)) :
    (μ.withDensity c).map f = (ν.withDensity d).map g := by
  have ma := P.right.projection_smooth.continuous.measurable
  have mb := P.right.anchor_smooth.continuous.measurable
  obtain ⟨C',hC⟩ := (local_of_pulls ha hb).charts ma mb
  exact compare_map C' hC ma mb hc.measurable hd.measurable (left_normalized P hP hc)
    (right_normalized P hd) hf hg agree

theorem recover_bases (hP : P.LeftPrincipal) {ρ : Measure E}
    (ha : Pulls P.right.projection μ ρ) (hb : Pulls P.right.anchor ν ρ)
    (hc : Cutoff G c) (hd : Cutoff H d) :
    (ρ.withDensity (d ∘ P.right.anchor)).map P.right.projection = μ ∧
    (ρ.withDensity (c ∘ P.right.projection)).map P.right.anchor = ν := by
  have ma := P.right.projection_smooth.continuous.measurable
  have mb := P.right.anchor_smooth.continuous.measurable
  exact ⟨ha.recover ma mb hd.measurable (right_normalized P hd),
    hb.recover mb ma hc.measurable (left_normalized P hP hc)⟩

end Comparison

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
  [BorelSpace B] [BorelSpace O] [MeasurableSpace.CountablySeparated B]
  [MeasurableSpace.CountablySeparated O] {μ : Measure B} {ν : Measure O}
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace.CountablySeparated V]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [StandardBorelSpace F]

/-- Every matching pair on the composite factors through a measurable middle observable. -/
theorem tensor_map (hP : P.LeftPrincipal) (hQ : Q.LeftPrincipal)
    {ρ : Measure E} {σ : Measure F} {ξ : Measure V} {r : V → ℝ≥0∞}
    (ha : Pulls P.right.projection μ ρ) (hb : Pulls P.right.anchor ν ρ)
    (hi : Pulls Q.right.projection ν σ) (hj : Pulls Q.right.anchor ξ σ)
    (hc : Cutoff G c) (hd : Cutoff H d) (hr : Cutoff K r)
    {f : B → Z} {l : V → Z} (hf : Measurable f) (hl : Measurable l)
    (agree : ∀ z, f ((recovered G SG H SH K SK P Q).right.projection z) =
      l ((recovered G SG H SH K SK P Q).right.anchor z)) :
    (μ.withDensity c).map f = (ξ.withDensity r).map l := by
  have raw (e : E) (t : F) (h : P.right.anchor e = Q.right.projection t) :
      f (P.right.projection e) = l (Q.right.anchor t) := by
    let z : Raw G SG H SH K SK P Q := ⟨(e,t),h⟩
    have eq := agree (quotientMap G SG H SH K SK P Q z)
    rw [quotientMap_anchor, ← Function.comp_apply (f := (recovered G SG H SH K SK P Q).right.projection),
      quotientMap_projection] at eq
    exact eq
  let s := Function.surjInv Q.right.projection_surjective
  have sec : Function.RightInverse s Q.right.projection :=
    Function.surjInv_eq Q.right.projection_surjective
  let g := l ∘ Q.right.anchor ∘ s
  have p : ∀ e, f (P.right.projection e) = g (P.right.anchor e) :=
    fun e => raw e _ (sec _).symm
  have q : ∀ t, g (Q.right.projection t) = l (Q.right.anchor t) := by
    intro t
    obtain ⟨e,he⟩ := hP.anchor_surjective (Q.right.projection t)
    rw [← he, ← p]
    exact raw e t he
  obtain ⟨D,_⟩ := (local_of_pulls hi hj).charts Q.right.projection_smooth.continuous.measurable
    Q.right.anchor_smooth.continuous.measurable
  have hg : Measurable g := by
    apply D.descend Q.right.projection_surjective
    rw [show g ∘ Q.right.projection = l ∘ Q.right.anchor from funext q]
    exact hl.comp Q.right.anchor_smooth.continuous.measurable
  exact (bibundle_map P hP ha hb hc hd hf hg p).trans (bibundle_map Q hQ hi hj hd hr hg hl q)

end SquareKit.EtaleIntegral

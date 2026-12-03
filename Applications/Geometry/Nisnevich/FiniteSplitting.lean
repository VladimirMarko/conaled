import Applications.Geometry.Nisnevich.SplittingSequence
import Applications.Geometry.Nisnevich.LocalSplitting
import Applications.Geometry.Nisnevich.Topology
import Mathlib.Order.Zorn
/-! Finite Nisnevich splitting over qcqs bases by maximality among all closed ideals.
Finite residue-lifting subfamilies and labelled affine refinements are constructed
from compact subsets supplied by the filtration. SquareTopology uses these results
for topology comparisons. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
namespace AlgebraicGeometry.Nisnevich
open Scheme.IdealSheafData Scheme.IdealSheafData.ClosedApproximation
set_option backward.isDefEq.respectTransparency false in
private lemma exists_maximal_nonsplit_of_qcqs {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFinitePresentation f] (I : X.IdealSheafData)
    (hI : ¬ Nonempty (SplittingSequence (pullback.fst I.subschemeι f))) :
    ∃ M : X.IdealSheafData, I ≤ M ∧
      Maximal (fun K ↦ ¬ Nonempty (SplittingSequence (pullback.fst K.subschemeι f))) M := by
  apply zorn_le_nonempty₀ _ _ I hI
  intro c hc hchain y hy
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let : IsDirectedOrder c := ⟨fun a b ↦ by
    obtain ⟨z, hz, ha, hb⟩ := hchain.directedOn a.1 a.2 b.1 b.2
    exact ⟨⟨z, hz⟩, ha, hb⟩⟩
  let F : c ⥤ X.IdealSheafData :=
    { obj := Subtype.val
      map e := homOfLE e.le }
  refine ⟨⨆ j, F.obj j, ?_, ?_⟩
  · intro h
    obtain ⟨t⟩ := h
    obtain ⟨j, tj, _⟩ := finite_sequence_descends_of_qcqs F f t
    exact hc j.2 ⟨tj⟩
  · intro z hz
    exact le_iSup F.obj ⟨z, hz⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A residue-split etale map over a nonempty qcqs scheme splits on a nonempty
open stratum with a finitely presented closed complement. -/
lemma exists_nonempty_split_complement_of_qcqs {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [Nonempty X]
    (f : Y ⟶ X) [Etale f]
    (hf : ∀ x, ∃ y, f y = x ∧ IsIso (f.residueFieldMap y)) :
    ∃ K : X.IdealSheafData, LocallyOfFinitePresentation K.subschemeι ∧
      (K.support.compl : Set X).Nonempty ∧
      ∃ s : Scheme.Opens.toScheme K.support.compl ⟶ Y,
        s ≫ f = Scheme.Opens.ι K.support.compl := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let x := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents x₀⟩
  obtain ⟨y, hy, hr⟩ := hf x.1
  let := hr
  have hx : closure {f y} ∈ irreducibleComponents X := by rw [hy]; exact x.2
  obtain ⟨U, hyU, s, hs⟩ := Scheme.exists_open_section_of_generic_point f y hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hyU U.isOpen
  change X.Opens at V
  obtain ⟨K, hK, hKV⟩ := exists_finitelyPresented_complement_of_qcqs V hV.isCompact
  have he : K.support.compl = V := by
    apply SetLike.coe_injective
    change (K.support : Set X)ᶜ = _
    rw [hKV, compl_compl]
  refine ⟨K, hK, ⟨f y, by rwa [he]⟩,
    X.homOfLE (le_of_eq he) ≫ X.homOfLE hVU ≫ s, ?_⟩
  simp [Category.assoc, hs]
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Removing a nonempty open stratum makes the defining ideal strictly larger. -/
lemma lt_sup_of_nonempty_complement {X : Scheme.{u}} (M L : X.IdealSheafData)
    (h : ((L.comap M.subschemeι).support.compl : Set M.subscheme).Nonempty) : M < M ⊔ L := by
  apply lt_of_le_not_ge le_sup_left
  intro hle
  obtain ⟨x, hx⟩ := h
  rw [support_comap] at hx
  have hm : M.subschemeι x ∈ M.support := (range_subschemeι M).le ⟨x, rfl⟩
  exact hx (support_antitone (le_sup_right.trans hle) hm)

set_option backward.isDefEq.respectTransparency false in
/-- Every closed subscheme of a qcqs base admits a finite splitting sequence
for the pullback of an etale residue-split map. The closed subscheme itself need
not be finitely presented. -/
lemma exists_closed_splitting_of_qcqs {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [Etale f]
    (hf : ∀ x, ∃ y, f y = x ∧ IsIso (f.residueFieldMap y)) (I : X.IdealSheafData) :
    Nonempty (SplittingSequence (pullback.fst I.subschemeι f)) := by
  classical
  by_contra hI
  obtain ⟨M, hIM, hM⟩ := exists_maximal_nonsplit_of_qcqs f I hI
  have : Nonempty M.subscheme := by
    by_contra h
    exact hM.1 ⟨.empty _ (not_nonempty_iff.mp h)⟩
  let : CompactSpace M.subscheme := QuasiCompact.compactSpace_of_compactSpace M.subschemeι
  let : QuasiSeparatedSpace M.subscheme := quasiSeparatedSpace_of_quasiSeparated M.subschemeι
  have hc : IsCover (fun _ : Unit ↦ Y) (fun _ ↦ f) := by
    apply (family_iff _ _).mpr
    exact ⟨fun x ↦ by obtain ⟨y, hy, hr⟩ := hf x; exact ⟨(), y, hy, hr⟩,
      fun _ ↦ inferInstance⟩
  have hres : ∀ x, ∃ y, pullback.fst M.subschemeι f y = x ∧
      IsIso ((pullback.fst M.subschemeι f).residueFieldMap y) := by
    intro x
    obtain ⟨_, y, hy, hr⟩ := ((family_iff _ _).mp (pullback_cover hc M.subschemeι)).1 x
    exact ⟨y, hy, hr⟩
  obtain ⟨K, hK, hnon, s, hs⟩ :=
    exists_nonempty_split_complement_of_qcqs (pullback.fst M.subschemeι f) hres
  let := hK
  obtain ⟨L, hL, hLK⟩ := exists_finitelyPresented_comap_eq_of_qcqs M K
  subst K
  let R := L.comap M.subschemeι
  have hproper : M < M ⊔ L := lt_sup_of_nonempty_complement M L hnon
  have hgood : Nonempty (SplittingSequence (pullback.fst (M ⊔ L).subschemeι f)) := by
    by_contra hbad
    exact (not_le_of_gt hproper) (hM.2 hbad le_sup_left)
  obtain ⟨t⟩ := hgood
  let z := (comapSupIso M L).hom
  have hz : z ≫ (M ⊔ L).subschemeι = R.subschemeι ≫ M.subschemeι := by
    rw [← inclusion_subschemeι (show M ≤ M ⊔ L from le_sup_left),
      ← Category.assoc, comapSupIso_hom_inclusion]
  let tr := t.pullbackAlong f _ z (R.subschemeι ≫ M.subschemeι) hz
  let tt := tr.unflatten f M.subschemeι R.subschemeι (R.subschemeι ≫ M.subschemeι) rfl
  exact hM.1 ⟨.step _ R hK s hs tt⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- An etale residue-split map over a qcqs scheme has a finite splitting sequence.
No quasi-compactness hypothesis is imposed on its source. -/
lemma exists_splitting_of_qcqs {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [Etale f]
    (hf : ∀ x, ∃ y, f y = x ∧ IsIso (f.residueFieldMap y)) :
    Nonempty (SplittingSequence f) := by
  obtain ⟨t⟩ := exists_closed_splitting_of_qcqs f hf ⊥
  let i := (⊥ : X.IdealSheafData).subschemeι
  let t' := t.pullbackAlong f i (inv i) (𝟙 X) (by simp [i])
  exact ⟨t'.map f (pullback.snd (𝟙 X) f) (by simpa using (pullback.condition (f := 𝟙 X) (g := f)).symm)⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
universe w
set_option backward.isDefEq.respectTransparency false in
/-- Field-valued lifts into the family give actual lifts into its coproduct. -/
lemma CompletelyDecomposed.sigmaDesc {X : Scheme.{u}} {ι : Type w} [Small.{u} ι]
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} (hf : CompletelyDecomposed U f) :
    ∀ x, ∃ y, Sigma.desc f y = x ∧ IsIso ((Sigma.desc f).residueFieldMap y) := by
  have hfield := (completelyDecomposed_iff_fieldLifting U f).mp hf
  have hsingle : CompletelyDecomposed (fun _ : Unit ↦ ∐ U) (fun _ ↦ Sigma.desc f) := by
    apply (completelyDecomposed_iff_fieldLifting _ _).mpr
    intro K _ a
    obtain ⟨i, b, hb⟩ := hfield K a
    exact ⟨(), b ≫ Sigma.ι U i, by simp [Category.assoc, hb]⟩
  intro x
  obtain ⟨_, y, hy, hr⟩ := hsingle x
  exact ⟨y, hy, hr⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A small completely decomposed etale family over a qcqs base has a finite
splitting sequence for its coproduct map. The coproduct source need not be quasi-compact. -/
lemma CompletelyDecomposed.exists_splitting_coproduct_of_qcqs
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type w} [Small.{u} ι]
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} [∀ i, Etale (f i)]
    (hf : CompletelyDecomposed U f) : Nonempty (SplittingSequence (Sigma.desc f)) := by
  have : Etale (Sigma.desc f) := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ ↦ inferInstance)
  exact exists_splitting_of_qcqs (Sigma.desc f) hf.sigmaDesc

/-- An arbitrary-index family has a scheme-universe refinement whose coproduct
has a finite splitting sequence. Original labels and actual coproduct-arrow
equations are retained; this does not assert a finite family refinement. -/
lemma CompletelyDecomposed.exists_small_splitting_of_qcqs
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type w}
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} [∀ i, Etale (f i)]
    (hf : CompletelyDecomposed U f) :
    ∃ pick : X → ι,
      CompletelyDecomposed (fun x ↦ U (pick x)) (fun x ↦ f (pick x)) ∧
      Nonempty (SplittingSequence (Sigma.desc (fun x ↦ f (pick x)))) ∧
      ∀ x, Sigma.ι (fun x ↦ U (pick x)) x ≫ Sigma.desc (fun x ↦ f (pick x)) = f (pick x) := by
  obtain ⟨pick, hp⟩ := exists_small_refinement hf
  exact ⟨pick, hp, hp.exists_splitting_coproduct_of_qcqs, fun x ↦ Sigma.ι_comp_desc _ _⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on composite residue fields forces an isomorphism on the outer map. -/
lemma residueFieldMap_isIso_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    [IsIso ((f ≫ g).residueFieldMap x)] : IsIso (g.residueFieldMap (f x)) := by
  have hc := (ConcreteCategory.isIso_iff_bijective ((f ≫ g).residueFieldMap x)).mp inferInstance
  rw [Scheme.residueFieldMap_comp] at hc
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(g.residueFieldMap (f x)).hom.injective, ?_⟩
  intro b
  obtain ⟨a, ha⟩ := hc.2 ((f.residueFieldMap x) b)
  exact ⟨a, (f.residueFieldMap x).hom.injective ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion induces isomorphisms of residue fields. -/
lemma residueFieldMap_isIso_of_closedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  have hs : Function.Surjective (f.stalkMap x ≫ X.residue x).hom :=
    IsLocalRing.residue_surjective.comp (f.stalkMap_surjective x)
  rw [← Scheme.residue_residueFieldMap] at hs
  intro a
  obtain ⟨b, hb⟩ := hs a
  exact ⟨Y.residue (f x) b, hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite splitting sequence over a quasi-compact base supplies a compact set of residue lifts. -/
lemma SplittingSequence.exists_compact_residue_carrier {X Y : Scheme.{u}} {f : Y ⟶ X}
    (t : SplittingSequence f) [CompactSpace X] :
    ∃ K : Set Y, IsCompact K ∧ ∀ x, ∃ y ∈ K, f y = x ∧ IsIso (f.residueFieldMap y) := by
  revert ‹CompactSpace X›
  induction t with
  | empty f hX => intro _; exact ⟨∅, isCompact_empty, fun x ↦ (hX.false x).elim⟩
  | @step X Y f I hI s hs tail ih =>
    intro hX
    let := hX
    let := hI
    let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
    obtain ⟨K, hK, hk⟩ := ih
    let U := I.support.compl
    have hU : CompactSpace U := isCompact_iff_compactSpace.mp
      (Scheme.IdealSheafData.isCompact_complement_of_locallyOfFinitePresentation_qc I)
    let K' := Set.range s ∪ (pullback.snd I.subschemeι f) '' K
    refine ⟨K', (isCompact_range s.continuous).union (hK.image (pullback.snd I.subschemeι f).continuous), ?_⟩
    intro x
    by_cases hx : x ∈ I.support
    · obtain ⟨z, rfl⟩ := (Scheme.IdealSheafData.range_subschemeι I).ge hx
      obtain ⟨y, hyK, hy, hr⟩ := hk z
      let := hr
      have hi : IsIso ((pullback.snd I.subschemeι f ≫ f).residueFieldMap y) := by
        rw [← pullback.condition, Scheme.residueFieldMap_comp]
        let := residueFieldMap_isIso_of_closedImmersion I.subschemeι ((pullback.fst I.subschemeι f) y)
        infer_instance
      refine ⟨pullback.snd I.subschemeι f y, Or.inr ⟨y, hyK, rfl⟩, ?_,
        residueFieldMap_isIso_of_comp (pullback.snd I.subschemeι f) f y⟩
      have hh := congrArg (fun g : pullback I.subschemeι f ⟶ X ↦ g y) (pullback.condition (f := I.subschemeι) (g := f))
      simpa only [Scheme.Hom.comp_apply, hy] using hh.symm
    · let z : U := ⟨x, hx⟩
      have hi : IsIso ((s ≫ f).residueFieldMap z) := by
        rw [hs]
        exact inferInstanceAs (IsIso ((Scheme.Opens.ι I.support.compl).residueFieldMap z))
      refine ⟨s z, Or.inl ⟨z, rfl⟩, ?_, residueFieldMap_isIso_of_comp s f z⟩
      exact congrArg (fun g : Scheme.Opens.toScheme U ⟶ X ↦ g z) hs
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
universe w
set_option backward.isDefEq.respectTransparency false in
/-- A splitting sequence for a coproduct over a quasi-compact base gives a finite residue-lifting subfamily. -/
lemma SplittingSequence.exists_finite_subfamily {X : Scheme.{u}} [CompactSpace X]
    {ι : Type w} [Small.{u} ι] {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X}
    (t : SplittingSequence (Sigma.desc f)) :
    ∃ S : Finset ι, CompletelyDecomposed (fun i : S ↦ U i.1) (fun i ↦ f i.1) := by
  obtain ⟨K, hK, hk⟩ := t.exists_compact_residue_carrier
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun i ↦ Set.range (Sigma.ι U i))
    (fun i ↦ (Sigma.ι U i).isOpenEmbedding.isOpen_range) (by
      intro y _
      obtain ⟨i, z, rfl⟩ := (sigmaOpenCover U).exists_eq y
      exact Set.mem_iUnion.mpr ⟨i, z, rfl⟩)
  refine ⟨S, fun x ↦ ?_⟩
  obtain ⟨y, hyK, hy, hr⟩ := hk x
  obtain ⟨i, hi, z, rfl⟩ := Set.mem_iUnion₂.mp (hS hyK)
  let := hr
  have hc : IsIso ((Sigma.ι U i ≫ Sigma.desc f).residueFieldMap z) := by
    rw [Scheme.residueFieldMap_comp]
    infer_instance
  refine ⟨⟨i, hi⟩, z, ?_, ?_⟩
  · change f i z = x
    rw [← Sigma.ι_comp_desc f i]
    exact hy
  · exact Eq.mp (congrArg (fun g : U i ⟶ X ↦ IsIso (g.residueFieldMap z))
      (Sigma.ι_comp_desc f i)) hc
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
universe w
/-- Finite residue-lifting subfamilies retain the original family labels. -/
lemma CompletelyDecomposed.exists_finite_subfamily_of_qcqs {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type w}
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} [∀ i, Etale (f i)]
    (hf : CompletelyDecomposed U f) :
    ∃ S : Finset ι, CompletelyDecomposed (fun i : S ↦ U i.1) (fun i ↦ f i.1) := by
  classical
  obtain ⟨pick, hp, ⟨t⟩, _⟩ := hf.exists_small_splitting_of_qcqs
  obtain ⟨T, hT⟩ := t.exists_finite_subfamily
  refine ⟨T.image pick, fun x ↦ ?_⟩
  obtain ⟨i, y, hy, hr⟩ := hT x
  exact ⟨⟨pick i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩, y, hy, hr⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
universe w
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A Nisnevich family over a qcqs scheme has a finite affine-open refinement.
The original labels and refinement maps are retained, and the composite covering arrows are qcqs. -/
lemma CompletelyDecomposed.exists_finite_affine_refinement_of_qcqs {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type w}
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} [∀ i, Etale (f i)]
    (hf : CompletelyDecomposed U f) :
    ∃ (n : ℕ) (label : Fin n → ι) (V : Fin n → Scheme.{u}) (g : ∀ j, V j ⟶ U (label j)),
      (∀ j, IsAffine (V j) ∧ IsOpenImmersion (g j) ∧ Etale (g j ≫ f (label j)) ∧
        QuasiCompact (g j ≫ f (label j)) ∧ QuasiSeparated (g j ≫ f (label j))) ∧
      CompletelyDecomposed V (fun j ↦ g j ≫ f (label j)) := by
  classical
  let A := Σ i, (U i).affineCover.I₀
  let W : A → Scheme.{u} := fun j ↦ (U j.1).affineCover.X j.2
  let a : ∀ j, W j ⟶ X := fun j ↦ (U j.1).affineCover.f j.2 ≫ f j.1
  have he (j : A) : Etale (a j) := by dsimp [a]; infer_instance
  have hW : CompletelyDecomposed W a := by
    intro x
    obtain ⟨i, y, hy, hr⟩ := hf x
    obtain ⟨j, z, rfl⟩ := (U i).affineCover.exists_eq y
    let := hr
    refine ⟨⟨i,j⟩, z, hy, ?_⟩
    dsimp [a]
    rw [Scheme.residueFieldMap_comp]
    infer_instance
  obtain ⟨S, hS⟩ := hW.exists_finite_subfamily_of_qcqs
  let e := (Fintype.equivFin S).symm
  let label : Fin (Fintype.card S) → ι := fun j ↦ (e j).1.1
  let V : Fin (Fintype.card S) → Scheme.{u} := fun j ↦ W (e j).1
  let g : ∀ j, V j ⟶ U (label j) := fun j ↦ (U (e j).1.1).affineCover.f (e j).1.2
  refine ⟨_, label, V, g, ?_, ?_⟩
  · intro j
    have ha : IsAffine (V j) := by dsimp [V, W]; infer_instance
    refine ⟨ha, ?_, ?_, ?_, ?_⟩
    · dsimp [g]; infer_instance
    · exact he (e j).1
    · exact quasiCompact_of_compactSpace _
    · infer_instance
  · intro x
    obtain ⟨j, y, hy, hr⟩ := hS x
    obtain ⟨k, rfl⟩ := e.surjective j
    exact ⟨k, y, hy, hr⟩
end AlgebraicGeometry.Nisnevich

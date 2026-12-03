import Applications.Geometry.Nisnevich.FiniteSplitting
import Applications.Geometry.Nisnevich.DistinguishedSquare
import Applications.Geometry.Nisnevich.Excision
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! Distinguished-square generation of the Nisnevich topology on the full qcqs category.
The proof constructs compact source neighborhoods, a shorter complement filtration,
and finite labelled affine refinements. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
universe u w uA vA
namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- A section of an étale morphism is an open immersion. -/
lemma isOpenImmersion_of_etale_section {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (s : X ⟶ Y) (hs : s ≫ f = 𝟙 X) : IsOpenImmersion s := by
  have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro A B g hg
    let := hg
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g))
  have h : IsOpenImmersion (s ≫ f) := by rw [hs]; infer_instance
  exact MorphismProperty.of_postcomp _ s f ‹Etale f› h

set_option backward.isDefEq.respectTransparency false in
/-- A neighborhood containing precisely the chosen closed-fiber section has invertible fiber projection. -/
lemma section_neighborhood_fiber_iso {X Y Z : Scheme.{u}}
    (p : Y ⟶ X) [Etale p] (j : Z ⟶ X) [IsClosedImmersion j]
    (s : Z ⟶ Y) (hs : s ≫ p = j)
    (W : Y.Opens) (hW : Set.range s ⊆ W)
    (hsep : ∀ z : (pullback j p : Scheme), pullback.snd j p z ∈ W →
      z ∈ Set.range (pullback.lift (𝟙 Z) s (by simpa using hs.symm))) :
    IsIso (pullback.fst j (W.ι ≫ p)) := by
  let a : Z ⟶ pullback j p := pullback.lift (𝟙 Z) s (by simpa using hs.symm)
  have ha : a ≫ pullback.fst j p = 𝟙 Z := by simp [a]
  let : IsOpenImmersion a := isOpenImmersion_of_etale_section _ a ha
  let s' := IsOpenImmersion.lift W.ι s (by simpa using hW)
  have hs' : s' ≫ W.ι = s := IsOpenImmersion.lift_fac _ _ _
  let d : Z ⟶ pullback j (W.ι ≫ p) := pullback.lift (𝟙 Z) s'
    (by simpa only [Category.id_comp, ← Category.assoc, hs'] using hs.symm)
  let b : pullback j (W.ι ≫ p) ⟶ pullback j p :=
    pullback.map _ _ _ _ (𝟙 _) W.ι (𝟙 _) (by simp) (by simp)
  have hb : Set.range b ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    apply hsep
    have he := congrArg (fun g : pullback j (W.ι ≫ p) ⟶ Y ↦ g z)
      (show b ≫ pullback.snd j p = pullback.snd j (W.ι ≫ p) ≫ W.ι by simp [b])
    rw [← Scheme.Hom.comp_apply, he]
    exact (pullback.snd j (W.ι ≫ p) z).property
  let c := IsOpenImmersion.lift a b hb
  have hc : c ≫ a = b := IsOpenImmersion.lift_fac _ _ _
  have hcf : c = pullback.fst j (W.ι ≫ p) := by
    have he := hc =≫ pullback.fst j p
    simpa [Category.assoc, ha, b] using he
  have hcs : c ≫ s = pullback.snd j (W.ι ≫ p) ≫ W.ι := by
    have he := hc =≫ pullback.snd j p
    simpa [Category.assoc, a, b] using he
  have hdf : d ≫ pullback.fst j (W.ι ≫ p) = 𝟙 Z := by simp [d]
  have hfd : pullback.fst j (W.ι ≫ p) ≫ d = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [Category.assoc, hdf]
    · apply (cancel_mono W.ι).mp
      simpa [Category.assoc, d, hs', ← hcf] using hcs
  exact ⟨⟨d, hfd, hdf⟩⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- Remove the other closed-fiber points and shrink to a compact open containing the section. -/
lemma exists_compact_section_neighborhood {X Y Z : Scheme.{u}} [CompactSpace Z]
    (p : Y ⟶ X) [Etale p] (j : Z ⟶ X) [IsClosedImmersion j]
    (s : Z ⟶ Y) (hs : s ≫ p = j) :
    ∃ W : Y.Opens, IsCompact (W : Set Y) ∧ Set.range s ⊆ W ∧
      IsIso (pullback.fst j (W.ι ≫ p)) := by
  let a : Z ⟶ pullback j p := pullback.lift (𝟙 Z) s (by simpa using hs.symm)
  have ha : a ≫ pullback.fst j p = 𝟙 Z := by simp [a]
  let : IsOpenImmersion a := isOpenImmersion_of_etale_section _ a ha
  let i := pullback.snd j p
  have hc : IsClosed (i '' (Set.range a)ᶜ) :=
    i.isClosedEmbedding.isClosedMap _ a.isOpenEmbedding.isOpen_range.isClosed_compl
  let O : Y.Opens := ⟨(i '' (Set.range a)ᶜ)ᶜ, hc.isOpen_compl⟩
  have hr : Set.range s ⊆ O := by
    rintro _ ⟨z, rfl⟩ ⟨b, hb, hbs⟩
    have haz : i (a z) = s z := congrArg (fun f : Z ⟶ Y ↦ f z)
      (show a ≫ i = s by simp [a, i])
    have he : b = a z := i.isClosedEmbedding.injective (hbs.trans haz.symm)
    exact hb ⟨z, he.symm⟩
  obtain ⟨W, hWc, hWo, hsW, hWO⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range s.continuous) O.isOpen hr
  refine ⟨⟨W, hWo⟩, hWc, hsW, section_neighborhood_fiber_iso p j s hs ⟨W,hWo⟩ hsW ?_⟩
  intro z hz
  by_contra hn
  exact hWO hz ⟨z, hn, rfl⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
set_option backward.isDefEq.respectTransparency false in
/-- An invertible fiber remains invertible after an actual factorization of its base map. -/
lemma fiber_iso_after_factor {X Y Z T : Scheme.{u}} (j : Z ⟶ X) (p : Y ⟶ X)
    [IsIso (pullback.fst j p)] (c : T ⟶ Z) : IsIso (pullback.fst (c ≫ j) p) := by
  let e := pullbackRightPullbackFstIso j p c
  have he : e.inv ≫ pullback.fst c (pullback.fst j p) = pullback.fst (c ≫ j) p := by
    simp [e]
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A compact closed-stratum section produces a distinguished square after shrinking the étale source.
The canonical reduced complement factors through the original closed scheme. -/
lemma exists_distinguished_refinement_of_closed_section {X Y : Scheme.{u}} [CompactSpace X]
    (p : Y ⟶ X) [Etale p] (I : X.IdealSheafData)
    (s : I.subscheme ⟶ Y) (hs : s ≫ p = I.subschemeι) :
    ∃ W : Y.Opens, IsCompact (W : Set Y) ∧ Set.range s ⊆ W ∧
      IsDistinguished (squareOfArrows (Scheme.Opens.ι I.support.compl) (W.ι ≫ p)) := by
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  obtain ⟨W, hW, hsW, hi⟩ := exists_compact_section_neighborhood p I.subschemeι s hs
  let := hi
  have hle : I ≤ Scheme.IdealSheafData.vanishingIdeal I.support := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.le_radical I
  let c := Scheme.IdealSheafData.inclusion hle
  have hc : c ≫ I.subschemeι = Scheme.ReducedClosed.ι I.support := by simp [c]
  have hr : IsIso (pullback.fst (Scheme.ReducedClosed.ι I.support) (W.ι ≫ p)) := by
    rw [← hc]
    exact fiber_iso_after_factor I.subschemeι (W.ι ≫ p) c
  have he : (Scheme.Opens.ι I.support.compl).opensRange.compl = I.support := by ext x; simp
  have hcanon : IsIso (pullback.fst
      (Scheme.ReducedClosed.ι (Scheme.Opens.ι I.support.compl).opensRange.compl) (W.ι ≫ p)) := by
    rw [he]
    exact hr
  exact ⟨W, hW, hsW, inferInstance⟩
end AlgebraicGeometry.Nisnevich

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AlgebraicGeometry.Nisnevich

/-- The property of being quasi-compact and quasi-separated. -/
def qcqs : ObjectProperty Scheme.{u} := fun X ↦ CompactSpace X ∧ QuasiSeparatedSpace X
/-- The full category of qcqs schemes, retaining all scheme morphisms. -/
abbrev QcqsScheme := qcqs.{u}.FullSubcategory
namespace QcqsScheme
abbrev forget : QcqsScheme.{u} ⥤ Scheme.{u} := qcqs.ι
instance (X : QcqsScheme.{u}) : CompactSpace X.obj := X.property.1
instance (X : QcqsScheme.{u}) : QuasiSeparatedSpace X.obj := X.property.2
def mk (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] : QcqsScheme.{u} :=
  ⟨X, inferInstance, inferInstance⟩
instance {X Y : QcqsScheme.{u}} (f : X ⟶ Y) : QuasiCompact f.hom := inferInstance
instance {X Y : QcqsScheme.{u}} (f : X ⟶ Y) : QuasiSeparated f.hom := inferInstance
section Pullback
variable {X Y Z : QcqsScheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
noncomputable def pullbackObj : QcqsScheme.{u} := by
  let : CompactSpace (pullback f.hom g.hom : Scheme) := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst f.hom g.hom)
  let : QuasiSeparatedSpace (pullback f.hom g.hom : Scheme) := quasiSeparatedSpace_of_quasiSeparated
    (pullback.fst f.hom g.hom)
  exact mk (pullback f.hom g.hom)
noncomputable def fst : pullbackObj f g ⟶ Y := ObjectProperty.homMk (pullback.fst f.hom g.hom)
noncomputable def snd : pullbackObj f g ⟶ Z := ObjectProperty.homMk (pullback.snd f.hom g.hom)
lemma square : IsPullback (fst f g) (snd f g) f g := by
  apply IsPullback.of_map_of_faithful forget
  exact IsPullback.of_hasPullback f.hom g.hom
instance : HasPullback f g := (square f g).hasPullback
instance : PreservesLimit (cospan f g) forget := by
  apply preservesLimit_of_preserves_limit_cone (square f g).isLimit
  exact ((square f g).cone.isLimitMapConeEquiv forget).symm
    (IsPullback.of_hasPullback f.hom g.hom).isLimit
end Pullback

def precoverage : Precoverage QcqsScheme.{u} := AlgebraicGeometry.Nisnevich.precoverage.comap forget
lemma family_iff {X : QcqsScheme.{u}} {ι : Type w} (U : ι → QcqsScheme.{u}) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U f ∈ precoverage X ↔
      CompletelyDecomposed (fun i ↦ (U i).obj) (fun i ↦ (f i).hom) ∧ ∀ i, Etale (f i).hom := by
  change (Presieve.ofArrows U f).map forget ∈ AlgebraicGeometry.Nisnevich.precoverage X.obj ↔ _
  rw [Presieve.map_ofArrows]
  exact AlgebraicGeometry.Nisnevich.family_iff _ _
abbrev topology : GrothendieckTopology QcqsScheme.{u} := precoverage.toGrothendieck
end QcqsScheme
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich.QcqsScheme
instance : precoverage.{u}.HasIsos := inferInstanceAs (AlgebraicGeometry.Nisnevich.precoverage.comap forget).HasIsos
instance : precoverage.{u}.IsStableUnderComposition := inferInstanceAs
  (AlgebraicGeometry.Nisnevich.precoverage.comap forget).IsStableUnderComposition
instance : precoverage.{u}.HasPullbacks where
  hasPullbacks_of_mem {X Y} R g hR := by
    constructor
    intro Z h hh
    infer_instance
instance : precoverage.{u}.IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} X U f hf Y g P p₁ p₂ hp := by
    change (Presieve.ofArrows P p₁).map forget ∈ AlgebraicGeometry.Nisnevich.precoverage Y.obj
    rw [Presieve.map_ofArrows]
    apply Precoverage.mem_coverings_of_isPullback (fun i ↦ (f i).hom)
      ((AlgebraicGeometry.Nisnevich.family_iff _ _).mpr ((family_iff _ _).mp hf)) g.hom
      (fun i ↦ (p₁ i).hom) (fun i ↦ (p₂ i).hom)
    intro i
    exact (hp i).map forget

inductive SquareCover (X : QcqsScheme.{u}) : Presieve X → Prop
  | empty (hX : IsEmpty X.obj) : SquareCover X ⊥
  | distinguished {U V : QcqsScheme.{u}} (i : U ⟶ X) (p : V ⟶ X)
      (h : IsDistinguished (squareOfArrows i.hom p.hom)) :
      SquareCover X (Presieve.ofArrows (pairFunction U V) (fun k ↦ WalkingPair.casesOn k i p))
/-- Actual distinguished squares and empty-object covers on the full qcqs category. -/
def squarePrecoverage : Precoverage QcqsScheme.{u} where coverings X := {R | SquareCover X R}
/-- The Grothendieck topology generated by distinguished squares and empty covers. -/
abbrev squareTopology : GrothendieckTopology QcqsScheme.{u} := squarePrecoverage.toGrothendieck
/-- Actual distinguished squares and empty-object covers on the full qcqs category. -/
lemma squarePrecoverage_le : squarePrecoverage.{u} ≤ precoverage := by
  intro X R hR
  cases hR with
  | empty hX =>
    rw [← Presieve.ofArrows_of_isEmpty (Y := fun _ : Empty ↦ X) (fun _ ↦ 𝟙 X)]
    apply (family_iff _ _).mpr
    exact ⟨fun x ↦ (hX.false x).elim, fun i ↦ i.elim⟩
  | distinguished i p h =>
    let := h
    let : IsOpenImmersion i.hom := h.openImmersion
    let : Etale p.hom := h.etale
    let : IsIso (pullback.fst (Scheme.ReducedClosed.ι i.hom.opensRange.compl) p.hom) := h.complementIso
    apply (family_iff _ _).mpr
    have hd := (AlgebraicGeometry.Nisnevich.family_iff _ _).mp (distinguished_cover i.hom p.hom)
    constructor
    · intro x
      obtain ⟨k, y, hy, hr⟩ := hd.1 x
      cases k
      · exact ⟨WalkingPair.left, y, hy, hr⟩
      · exact ⟨WalkingPair.right, y, hy, hr⟩
    · rintro (_ | _) <;> infer_instance
/-- The Grothendieck topology generated by distinguished squares and empty covers. -/
lemma squareTopology_le : squareTopology.{u} ≤ topology := Precoverage.toGrothendieck_mono squarePrecoverage_le
lemma empty_mem_squareTopology (X : QcqsScheme.{u}) [IsEmpty X.obj] :
    (⊥ : Sieve X) ∈ squareTopology X := by
  simpa using Precoverage.generate_mem_toGrothendieck (J := squarePrecoverage)
    (SquareCover.empty (X := X) inferInstance)
lemma distinguished_mem_squareTopology {X U V : QcqsScheme.{u}} (i : U ⟶ X) (p : V ⟶ X)
    [IsDistinguished (squareOfArrows i.hom p.hom)] : Sieve.ofTwoArrows i p ∈ squareTopology X :=
  Precoverage.generate_mem_toGrothendieck (SquareCover.distinguished i p inferInstance)
end AlgebraicGeometry.Nisnevich.QcqsScheme

namespace AlgebraicGeometry.Nisnevich.QcqsScheme
private lemma singleton_cover_of_splitting_aux (n : ℕ) :
    ∀ {X Y : QcqsScheme.{u}} (f : Y ⟶ X) [Etale f.hom]
      (t : SplittingSequence f.hom), t.length ≤ n →
      Sieve.generate (Presieve.singleton f) ∈ squareTopology X := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y f hf t hn
    let R := Sieve.generate (Presieve.singleton f)
    rcases t.exists_last_closed_section with hX | ⟨I, hI, s, hs, t', ht'⟩
    · let := hX
      exact squareTopology.superset_covering bot_le (empty_mem_squareTopology X)
    · let := hI
      obtain ⟨W, hW, hsW, hdist⟩ := exists_distinguished_refinement_of_closed_section f.hom I s hs
      let : CompactSpace (Scheme.Opens.toScheme I.support.compl) := isCompact_iff_compactSpace.mp
        (Scheme.IdealSheafData.isCompact_complement_of_locallyOfFinitePresentation_qc I)
      let : QuasiSeparatedSpace (Scheme.Opens.toScheme I.support.compl) :=
        quasiSeparatedSpace_of_quasiSeparated (Scheme.Opens.ι I.support.compl)
      let : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
      let : QuasiSeparatedSpace W.toScheme := quasiSeparatedSpace_of_quasiSeparated W.ι
      let U := mk (Scheme.Opens.toScheme I.support.compl)
      let V := mk W.toScheme
      let i : U ⟶ X := ObjectProperty.homMk (Scheme.Opens.ι I.support.compl)
      let r : V ⟶ Y := ObjectProperty.homMk W.ι
      let p : V ⟶ X := r ≫ f
      have hd : IsDistinguished (squareOfArrows i.hom p.hom) := hdist
      have hcov : Sieve.ofTwoArrows i p ∈ squareTopology X := distinguished_mem_squareTopology i p
      have hu : R.pullback i ∈ squareTopology U := by
        have : Etale (fst i f).hom := inferInstanceAs (Etale (pullback.fst i.hom f.hom))
        have hshort := ih t'.length (ht'.trans_le hn) (fst i f) t' le_rfl
        apply squareTopology.superset_covering _ hshort
        rw [Sieve.generate_le_iff]
        intro Z a ha
        cases ha
        change R (fst i f ≫ i)
        rw [(square i f).w]
        exact R.downward_closed (Sieve.le_generate _ _ _ (Presieve.singleton_self f)) (snd i f)
      have hp : R.pullback p ∈ squareTopology V := by
        apply squareTopology.covering_of_eq_top
        apply R.pullback_eq_top_of_mem
        exact R.downward_closed (Sieve.le_generate _ _ _ (Presieve.singleton_self f)) r
      apply squareTopology.transitive hcov R
      intro Z a ha
      obtain ⟨k, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
      cases k
      · exact squareTopology.pullback_stable b hu
      · exact squareTopology.pullback_stable b hp
/-- A finite splitting sequence makes an étale singleton cover in the square topology. -/
lemma singleton_cover_of_splitting {X Y : QcqsScheme.{u}} (f : Y ⟶ X) [Etale f.hom]
    (t : SplittingSequence f.hom) : Sieve.generate (Presieve.singleton f) ∈ squareTopology X :=
  singleton_cover_of_splitting_aux t.length f t le_rfl
end AlgebraicGeometry.Nisnevich.QcqsScheme

namespace AlgebraicGeometry.Nisnevich
/-- Two opens covering their union form a distinguished square. -/
lemma distinguished_of_open_union {X : Scheme.{u}} (U V : X.Opens) (h : U ⊔ V = ⊤) :
    IsDistinguished (squareOfArrows U.ι V.ι) := by
  have hi : IsIso (pullback.fst (Scheme.ReducedClosed.ι U.compl) V.ι) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply SetLike.coe_injective
    change Set.range (pullback.fst (Scheme.ReducedClosed.ι U.compl) V.ι) = Set.univ
    rw [Scheme.Pullback.range_fst]
    apply Set.eq_univ_of_forall
    intro z
    have hz : Scheme.ReducedClosed.ι U.compl z ∉ U :=
      (Scheme.ReducedClosed.range_ι U.compl).le ⟨z, rfl⟩
    have hu : Scheme.ReducedClosed.ι U.compl z ∈ U ⊔ V := by rw [h]; trivial
    rw [Scheme.Opens.range_ι]
    exact hu.resolve_left hz
  have hcanon : IsIso (pullback.fst (Scheme.ReducedClosed.ι U.ι.opensRange.compl) V.ι) := by
    rw [Scheme.Opens.opensRange_ι]
    exact hi
  infer_instance
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich.QcqsScheme
noncomputable def openObj (X : QcqsScheme.{u}) (U : X.obj.Opens) (hU : IsCompact (U : Set X.obj)) : QcqsScheme.{u} := by
  let : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  let : QuasiSeparatedSpace U.toScheme := quasiSeparatedSpace_of_quasiSeparated U.ι
  exact mk U.toScheme
noncomputable def openι (X : QcqsScheme.{u}) (U : X.obj.Opens) (hU : IsCompact (U : Set X.obj)) :
    openObj X U hU ⟶ X := ObjectProperty.homMk U.ι

/-- Finite compact-open covers are generated by distinguished squares and empty covers. -/
lemma cover_of_finite_compact_opens (n : ℕ) :
    ∀ (X : QcqsScheme.{u}) (R : Sieve X) (V : Fin n → X.obj.Opens)
      (hc : ∀ j, IsCompact (V j : Set X.obj)),
      (⨆ j, V j) = ⊤ → (∀ j, R (openι X (V j) (hc j))) → R ∈ squareTopology X := by
  induction n with
  | zero =>
    intro X R V hc he hm
    have hX : IsEmpty X.obj := by
      constructor
      intro x
      have hx : x ∈ ⨆ j, V j := by rw [he]; trivial
      simp at hx
    let := hX
    exact squareTopology.superset_covering bot_le (empty_mem_squareTopology X)
  | succ n ih =>
    intro X R V hc he hm
    let O : X.obj.Opens := ⨆ j : Fin n, V j.succ
    have hO : IsCompact (O : Set X.obj) := by
      simpa only [O, TopologicalSpace.Opens.coe_iSup] using isCompact_iUnion (fun j : Fin n ↦ hc j.succ)
    have hv : V 0 ⊔ O = ⊤ := by
      rw [← he]
      ext x
      simp [O, Fin.exists_fin_succ]
    let A := openObj X (V 0) (hc 0)
    let B := openObj X O hO
    let i : A ⟶ X := openι X (V 0) (hc 0)
    let p : B ⟶ X := openι X O hO
    have hd : IsDistinguished (squareOfArrows i.hom p.hom) := distinguished_of_open_union _ _ hv
    have hi : R.pullback i ∈ squareTopology A := by
      apply squareTopology.covering_of_eq_top
      exact R.pullback_eq_top_of_mem (hm 0)
    have hp : R.pullback p ∈ squareTopology B := by
      let : CompactSpace O.toScheme := isCompact_iff_compactSpace.mp hO
      let W : Fin n → B.obj.Opens := fun j ↦ O.ι ⁻¹ᵁ V j.succ
      have hW (j : Fin n) : IsCompact (W j : Set B.obj) :=
        QuasiCompact.isCompact_preimage (f := O.ι) (V j.succ) (V j.succ).isOpen (hc j.succ)
      apply ih B (R.pullback p) W hW
      · change (⨆ j : Fin n, O.ι ⁻¹ᵁ V j.succ) = ⊤
        rw [← Scheme.Hom.preimage_iSup]
        ext x
        exact iff_true_intro x.property
      · intro j
        let a : openObj B (W j) (hW j) ⟶ openObj X (V j.succ) (hc j.succ) :=
          ObjectProperty.homMk (O.ι ∣_ V j.succ)
        change R (openι B (W j) (hW j) ≫ p)
        have hcomp : openι B (W j) (hW j) ≫ p = a ≫ openι X (V j.succ) (hc j.succ) := by
          apply ObjectProperty.hom_ext
          exact (morphismRestrict_ι O.ι (V j.succ)).symm
        rw [hcomp]
        exact R.downward_closed (hm j.succ) a
    apply squareTopology.transitive (distinguished_mem_squareTopology i p) R
    intro Z a ha
    obtain ⟨k, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
    cases k
    · exact squareTopology.pullback_stable b hi
    · exact squareTopology.pullback_stable b hp
end AlgebraicGeometry.Nisnevich.QcqsScheme

namespace AlgebraicGeometry.Nisnevich.QcqsScheme
/-- Arbitrary indexed Nisnevich families generate covering sieves in the square topology. -/
lemma family_cover_in_squareTopology {X : QcqsScheme.{u}} {ι : Type w}
    (U : ι → QcqsScheme.{u}) (f : ∀ i, U i ⟶ X)
    (hf : Presieve.ofArrows U f ∈ precoverage X) : Sieve.ofArrows U f ∈ squareTopology X := by
  have hc := (family_iff U f).mp hf
  let (i : ι) : Etale (f i).hom := hc.2 i
  obtain ⟨n, label, V, g, hg, hV⟩ := hc.1.exists_finite_affine_refinement_of_qcqs
  let (j : Fin n) : IsAffine (V j) := (hg j).1
  let a : ∀ j, V j ⟶ X.obj := fun j ↦ g j ≫ (f (label j)).hom
  let (j : Fin n) : Etale (a j) := (hg j).2.2.1
  let P := mk (∐ V)
  let p : P ⟶ X := ObjectProperty.homMk (Sigma.desc a)
  have hp : Etale p.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ ↦ inferInstance)
  obtain ⟨t⟩ := hV.exists_splitting_coproduct_of_qcqs
  have hpcov := singleton_cover_of_splitting p t
  let R := Sieve.ofArrows U f
  have hpR : R.pullback p ∈ squareTopology P := by
    let O : Fin n → P.obj.Opens := fun j ↦ (Sigma.ι V j).opensRange
    have hO (j : Fin n) : IsCompact (O j : Set P.obj) := isCompact_range (Sigma.ι V j).continuous
    apply cover_of_finite_compact_opens n P (R.pullback p) O hO
    · exact (sigmaOpenCover V).iSup_opensRange
    · intro j
      let b : (O j).toScheme ⟶ V j := IsOpenImmersion.lift (Sigma.ι V j) (O j).ι (by
        rw [Scheme.Opens.range_ι]
        exact subset_rfl)
      have hb : b ≫ Sigma.ι V j = (O j).ι := IsOpenImmersion.lift_fac _ _ _
      let c : openObj P (O j) (hO j) ⟶ U (label j) := ObjectProperty.homMk (b ≫ g j)
      have he : openι P (O j) (hO j) ≫ p = c ≫ f (label j) := by
        apply ObjectProperty.hom_ext
        change (O j).ι ≫ Sigma.desc a = (b ≫ g j) ≫ (f (label j)).hom
        rw [← hb, Category.assoc, Sigma.ι_comp_desc]
        rfl
      change R (openι P (O j) (hO j) ≫ p)
      rw [he]
      exact R.downward_closed (Sieve.ofArrows_mk U f (label j)) c
  apply squareTopology.transitive hpcov R
  intro Z b hb
  obtain ⟨T, c, d, hd, rfl⟩ := hb
  cases hd
  exact squareTopology.pullback_stable c hpR

/-- The Nisnevich family topology on qcqs schemes equals the square-generated topology. -/
lemma topology_eq_squareTopology : topology.{u} = squareTopology := by
  apply le_antisymm _ squareTopology_le
  rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X R hR
  obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
  exact family_cover_in_squareTopology U f hR
end AlgebraicGeometry.Nisnevich.QcqsScheme

namespace AlgebraicGeometry.Nisnevich
/-- Distinguished-square and empty covers on all schemes. -/
inductive SchemeSquareCover (X : Scheme.{u}) : Presieve X → Prop
  | empty (hX : IsEmpty X) : SchemeSquareCover X ⊥
  | distinguished {U V : Scheme.{u}} (i : U ⟶ X) (p : V ⟶ X)
      (h : IsDistinguished (squareOfArrows i p)) :
      SchemeSquareCover X (Presieve.ofArrows (pairFunction U V) (fun k ↦ WalkingPair.casesOn k i p))
/-- The square and empty generators on all schemes. -/
def schemeSquarePrecoverage : Precoverage Scheme.{u} where coverings X := {R | SchemeSquareCover X R}
/-- Arbitrary open covers and distinguished-square covers, without a compactness restriction. -/
def openSquarePrecoverage : Precoverage Scheme.{u} := Scheme.precoverage @IsOpenImmersion ⊔ schemeSquarePrecoverage
/-- The topology generated by arbitrary open covers and distinguished squares. -/
abbrev openSquareTopology : GrothendieckTopology Scheme.{u} := openSquarePrecoverage.toGrothendieck
/-- Arbitrary open covers and distinguished-square covers, without a compactness restriction. -/
lemma openSquarePrecoverage_le : openSquarePrecoverage.{u} ≤ precoverage := by
  apply sup_le zariski_precoverage_le
  intro X R hR
  cases hR with
  | empty hX =>
    rw [← Presieve.ofArrows_of_isEmpty (Y := fun _ : Empty ↦ X) (fun _ ↦ 𝟙 X)]
    apply (family_iff _ _).mpr
    exact ⟨fun x ↦ (hX.false x).elim, fun i ↦ i.elim⟩
  | distinguished i p h =>
    let : IsOpenImmersion i := h.openImmersion
    let : Etale p := h.etale
    let : IsIso (pullback.fst (Scheme.ReducedClosed.ι i.opensRange.compl) p) := h.complementIso
    exact distinguished_cover i p
/-- The topology generated by arbitrary open covers and distinguished squares. -/
lemma openSquareTopology_le : openSquareTopology.{u} ≤ topology :=
  Precoverage.toGrothendieck_mono openSquarePrecoverage_le
lemma zariski_le_openSquareTopology : Scheme.zariskiTopology ≤ openSquareTopology.{u} :=
  Precoverage.toGrothendieck_mono le_sup_left

instance qcqsForget_isCoverDense : QcqsScheme.forget.{u}.IsCoverDense openSquareTopology where
  is_cover X := by
    have hc : Sieve.ofArrows X.affineCover.X X.affineCover.f ∈ openSquareTopology X :=
      Precoverage.generate_mem_toGrothendieck (J := openSquarePrecoverage) (Or.inl X.affineCover.mem₀)
    apply openSquareTopology.superset_covering _ hc
    rw [Sieve.generate_le_iff]
    intro Y f hf
    cases hf with
    | mk i =>
      exact Presieve.in_coverByImage QcqsScheme.forget (Y := QcqsScheme.mk (X.affineCover.X i)) (X.affineCover.f i)

lemma qcqs_topology_le_restricted_openSquareTopology : QcqsScheme.topology.{u} ≤
    QcqsScheme.forget.restrictedTopology openSquareTopology := by
  rw [QcqsScheme.topology_eq_squareTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X R hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff, Functor.mem_restrictedTopology_iff]
  rw [← Sieve.generate_map_eq_functorPushforward]
  cases hR with
  | empty hX =>
    have h : (⊥ : Presieve X.obj) ∈ openSquarePrecoverage X.obj := Or.inr (.empty hX)
    simpa using Precoverage.generate_mem_toGrothendieck h
  | distinguished i p h =>
    have hh : (Presieve.ofArrows (pairFunction _ _) (fun k ↦ WalkingPair.casesOn k i.hom p.hom)) ∈
        openSquarePrecoverage X.obj := Or.inr (.distinguished i.hom p.hom h)
    have hc := Precoverage.generate_mem_toGrothendieck hh
    apply openSquareTopology.superset_covering _ hc
    rw [Presieve.map_ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    rintro (_ | _)
    · exact Sieve.ofArrows_mk _ _ WalkingPair.left
    · exact Sieve.ofArrows_mk _ _ WalkingPair.right
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
lemma qcqs_family_cover_in_openSquareTopology {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) (hf : IsCover U f) :
    Sieve.ofArrows U f ∈ openSquareTopology X := by
  have hc := (family_iff U f).mp hf
  let (i : ι) : Etale (f i) := hc.2 i
  obtain ⟨n, label, V, g, hg, hV⟩ := hc.1.exists_finite_affine_refinement_of_qcqs
  let (j : Fin n) : IsAffine (V j) := (hg j).1
  let A := QcqsScheme.mk X
  let B : Fin n → QcqsScheme.{u} := fun j ↦ QcqsScheme.mk (V j)
  let a : ∀ j, B j ⟶ A := fun j ↦ ObjectProperty.homMk (g j ≫ f (label j))
  have hq : Sieve.ofArrows B a ∈ QcqsScheme.topology A :=
    Precoverage.generate_mem_toGrothendieck ((QcqsScheme.family_iff _ _).mpr
      ⟨hV, fun j ↦ (hg j).2.2.1⟩)
  have hm := (Functor.coverPreserving_restrictedTopology QcqsScheme.forget openSquareTopology).cover_preserve
    (qcqs_topology_le_restricted_openSquareTopology A hq)
  apply openSquareTopology.superset_covering _ hm
  rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_ofArrows, Sieve.generate_le_iff,
    Presieve.ofArrows_le_iff]
  intro j
  exact (Sieve.ofArrows U f).downward_closed (Sieve.ofArrows_mk U f (label j)) (g j)

lemma family_cover_in_openSquareTopology {X : Scheme.{u}} {ι : Type w}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) (hf : IsCover U f) :
    Sieve.ofArrows U f ∈ openSquareTopology X := by
  let R := Sieve.ofArrows U f
  have hc : Sieve.ofArrows X.affineCover.X X.affineCover.f ∈ openSquareTopology X :=
    Precoverage.generate_mem_toGrothendieck (J := openSquarePrecoverage) (Or.inl X.affineCover.mem₀)
  have hlocal (j : X.affineCover.I₀) : R.pullback (X.affineCover.f j) ∈ openSquareTopology (X.affineCover.X j) := by
    have hp := qcqs_family_cover_in_openSquareTopology _ _ (pullback_cover hf (X.affineCover.f j))
    apply openSquareTopology.superset_covering _ hp
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    change R (pullback.fst (X.affineCover.f j) (f i) ≫ X.affineCover.f j)
    rw [pullback.condition]
    exact R.downward_closed (Sieve.ofArrows_mk U f i) (pullback.snd _ _)
  apply openSquareTopology.transitive hc R
  intro Y a ha
  obtain ⟨j, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
  exact openSquareTopology.pullback_stable b (hlocal j)

/-- On all schemes the Nisnevich topology is generated by arbitrary open covers and distinguished squares. -/
lemma topology_eq_openSquareTopology : topology.{u} = openSquareTopology := by
  apply le_antisymm _ openSquareTopology_le
  rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X R hR
  obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
  exact family_cover_in_openSquareTopology U f hR
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich
/-- Empty matching data has a unique amalgamation exactly when the presheaf value is terminal in types. -/
lemma empty_matching_iff_unique {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Type w) (X : C) :
    Presieve.IsSheafFor P (⊥ : Presieve X) ↔ Nonempty (Unique (P.obj (op X))) := by
  constructor
  · intro h
    obtain ⟨t, ht, hu⟩ := h (fun _ _ h ↦ h.elim) (by intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ he; exact h₁.elim)
    exact ⟨⟨⟨t⟩, fun a ↦ hu a (by intro _ _ h; exact h.elim)⟩⟩
  · rintro ⟨h⟩
    let := h
    intro x hx
    exact ⟨default, (by intro _ _ h; exact h.elim), fun a _ ↦ Subsingleton.elim _ _⟩
end AlgebraicGeometry.Nisnevich

namespace AlgebraicGeometry.Nisnevich.QcqsScheme
/-- Ordinary sheafhood is empty-object uniqueness and matching for all pullbacks of square covers. -/
lemma types_isSheaf_iff_empty_and_square_matching (P : QcqsScheme.{u}ᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf topology P ↔
      (∀ X : QcqsScheme.{u}, IsEmpty X.obj → Nonempty (Unique (P.obj (op X)))) ∧
      ∀ {X Y U V : QcqsScheme.{u}} (f : Y ⟶ X) (i : U ⟶ X) (p : V ⟶ X),
        IsDistinguished (squareOfArrows i.hom p.hom) →
        Presieve.IsSheafFor P ((Sieve.ofTwoArrows i p).pullback f).arrows := by
  rw [topology_eq_squareTopology, isSheaf_iff_isSheaf_of_type,
    squarePrecoverage.isSheaf_toGrothendieck_iff]
  constructor
  · intro h
    constructor
    · intro X hX
      apply (empty_matching_iff_unique P X).mp
      simpa using h (f := 𝟙 X) ⊥ (SquareCover.empty hX)
    · intro X Y U V f i p hd
      exact h _ (SquareCover.distinguished i p hd)
  · rintro ⟨he, hs⟩ X Y f R hR
    cases hR with
    | empty hX =>
      have hY : IsEmpty Y.obj := ⟨fun y ↦ hX.false (f.hom y)⟩
      simpa using (empty_matching_iff_unique P Y).mpr (he Y hY)
    | distinguished i p h => exact hs f i p h

lemma isSheaf_iff_squareTopology {A : Type uA} [Category.{vA} A]
    (F : QcqsScheme.{u}ᵒᵖ ⥤ A) : Presheaf.IsSheaf topology F ↔ Presheaf.IsSheaf squareTopology F := by
  rw [topology_eq_squareTopology]
/-- The empty-object condition remains terminality for arbitrary categorical coefficients. -/
noncomputable def emptyValueIsTerminal {A : Type uA} [Category.{vA} A]
    (F : QcqsScheme.{u}ᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf squareTopology F)
    (X : QcqsScheme.{u}) [IsEmpty X.obj] : IsTerminal (F.obj (op X)) :=
  Sheaf.isTerminalOfBotCover ⟨F, hF⟩ X (empty_mem_squareTopology X)
end AlgebraicGeometry.Nisnevich.QcqsScheme


namespace AlgebraicGeometry.Nisnevich
/-- Ordinary sheafhood on all schemes retains arbitrary open-cover descent. -/
lemma isSheaf_iff_openSquareTopology {A : Type uA} [Category.{vA} A]
    (F : Scheme.{u}ᵒᵖ ⥤ A) : Presheaf.IsSheaf topology F ↔ Presheaf.IsSheaf openSquareTopology F := by
  rw [topology_eq_openSquareTopology]

/-- The empty generator gives terminal values for independent coefficient universes. -/
noncomputable def openSquare_emptyValueIsTerminal {A : Type uA} [Category.{vA} A]
    (F : Scheme.{u}ᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf openSquareTopology F)
    (X : Scheme.{u}) [IsEmpty X] : IsTerminal (F.obj (op X)) := by
  apply Sheaf.isTerminalOfBotCover ⟨F, hF⟩ X
  simpa using Precoverage.generate_mem_toGrothendieck (J := openSquarePrecoverage)
    (show (⊥ : Presieve X) ∈ openSquarePrecoverage X from Or.inr (.empty inferInstance))

/-- The accepted self-overlap excision theorem applies to the open-and-square topology. -/
lemma openSquareTopology_excision (sq : Square Scheme.{u}) [IsDistinguished sq]
    {A : Type uA} [Category.{vA} A] (F : Scheme.{u}ᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf openSquareTopology F) : (sq.op.map F).IsPullback :=
  sheaf_excision sq F ((isSheaf_iff_openSquareTopology F).mpr hF)

/-- Degreewise ordinary excision keeps simplicial coefficients separate from hyperdescent. -/
lemma openSquareTopology_degreewise_excision (sq : Square Scheme.{u}) [IsDistinguished sq]
    (P : Scheme.{u}ᵒᵖ ⥤ SSet.{w})
    (hP : ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf openSquareTopology (P ⋙ (evaluation _ _).obj n))
    (n : SimplexCategoryᵒᵖ) : (sq.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback :=
  openSquareTopology_excision sq _ (hP n)
end AlgebraicGeometry.Nisnevich

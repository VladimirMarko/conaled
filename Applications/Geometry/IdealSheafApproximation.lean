import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Data.Finset.Order

/-! Finite-type ideal approximation and extension with actual ideal-sheaf equalities.
Affine extension helpers support closed-filtration descent. Directed-supremum
compactness applies to quasi-compact schemes; bounded open-ideal extension
over qcqs schemes is constructed by finite affine-cover gluing. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated ideal on an affine scheme defines a finitely presented
closed immersion. Quasi-compactness and separation are inherited from closedness. -/
lemma locallyOfFinitePresentation_subschemeι_of_fg
    {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData)
    (hI : (I.ideal ⟨⊤, isAffineOpen_top X⟩).FG) :
    LocallyOfFinitePresentation I.subschemeι := by
  let : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  apply RingHom.FinitePresentation.of_surjective
  · exact I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩
  · change (RingHom.ker (I.subschemeι.app (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)).hom).FG
    rw [I.ker_subschemeι_app]
    exact hI
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A compact open in an affine scheme has a finitely presented closed complement.
The ideal is not replaced by its radical. -/
lemma exists_finitelyPresented_complement_of_affine
    {X : Scheme.{u}} [IsAffine X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ I : X.IdealSheafData, LocallyOfFinitePresentation I.subschemeι ∧
      (I.support : Set X) = (U : Set X)ᶜ := by
  obtain ⟨J, hJ, hzero⟩ := PrimeSpectrum.isCompact_isOpen_iff_ideal.mp
    ⟨hU.image X.isoSpec.hom.continuous,
      X.isoSpec.hom.isOpenEmbedding.isOpenMap _ U.isOpen⟩
  refine ⟨ofIdealTop J, locallyOfFinitePresentation_subschemeι_of_fg _ ?_, ?_⟩
  · simpa using hJ
  · apply compl_injective
    simp only [coe_support_ofIdealTop, compl_compl]
    rw [← X.toSpecΓ_preimage_zeroLocus, ← Set.preimage_compl, hzero]
    exact Set.preimage_image_eq _ X.isoSpec.hom.isOpenEmbedding.injective
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Summing ideal sheaves gives the actual pullback of their closed subschemes. -/
lemma sup_isPullback {X : Scheme.{u}} (I J : X.IdealSheafData) :
    IsPullback (inclusion (show I ≤ I ⊔ J from le_sup_left))
      (inclusion (show J ≤ I ⊔ J from le_sup_right)) I.subschemeι J.subschemeι := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk
    (inclusion (show I ≤ I ⊔ J from le_sup_left))
    (inclusion (show J ≤ I ⊔ J from le_sup_right)) (by simp))
  refine PullbackCone.IsLimit.mk _ (fun s ↦ IsClosedImmersion.lift (I ⊔ J).subschemeι
    (s.fst ≫ I.subschemeι) ?_) ?_ ?_ ?_
  · rw [ker_subschemeι]
    apply sup_le
    · simpa using s.fst.le_ker_comp I.subschemeι
    · rw [s.condition]
      simpa using s.snd.le_ker_comp J.subschemeι
  · intro s
    apply (cancel_mono I.subschemeι).mp
    simp
  · intro s
    apply (cancel_mono J.subschemeι).mp
    simp [s.condition]
  · intro s m hm₁ hm₂
    apply (cancel_mono (I ⊔ J).subschemeι).mp
    simp only [IsClosedImmersion.lift_fac]
    calc
      m ≫ (I ⊔ J).subschemeι =
          m ≫ inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ I.subschemeι := by simp
      _ = s.fst ≫ I.subschemeι := by rw [← Category.assoc, hm₁]
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
/-- Intersecting with a finitely presented closed subscheme remains finitely presented. -/
lemma locallyOfFinitePresentation_sup_inclusion {X : Scheme.{u}} (I J : X.IdealSheafData)
    [LocallyOfFinitePresentation J.subschemeι] :
    LocallyOfFinitePresentation (inclusion (show I ≤ I ⊔ J from le_sup_left)) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (sup_isPullback I J).flip
    (inferInstance : LocallyOfFinitePresentation J.subschemeι)
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- On affine schemes, pulling back an ideal sheaf extends its global-sections ideal. -/
lemma ideal_comap_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (K : Y.IdealSheafData) (f : X ⟶ Y) :
    (K.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (K.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply eq_of_forall_ge_iff
  intro L
  have hL : (K.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ ≤ L ↔ K.comap f ≤ ofIdealTop L := by
    constructor
    · intro h
      apply le_of_isAffine
      simpa using h
    · intro h
      simpa using h ⟨⊤, isAffineOpen_top X⟩
  rw [hL, ← le_map_iff_comap_le, Ideal.map_le_iff_le_comap]
  have he : ((ofIdealTop L).map f).ideal ⟨⊤, isAffineOpen_top Y⟩ = L.comap f.appTop.hom := by
    rw [ideal_map_of_isAffineHom]
    simp
  constructor
  · intro h
    simpa [he] using h ⟨⊤, isAffineOpen_top Y⟩
  · intro h
    apply le_of_isAffine
    simpa [he] using h

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal
/-- A finitely generated ideal in a quotient lifts to a finitely generated ideal. -/
lemma exists_fg_map_eq_of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (K : Ideal S) (hK : K.FG) :
    ∃ J : Ideal R, J.FG ∧ J.map f = K := by
  classical
  obtain ⟨s, hs⟩ := hK
  choose a ha using fun x : s ↦ hf x.1
  refine ⟨span (Set.range a), Submodule.fg_span (Set.finite_range a), ?_⟩
  rw [map_span]
  have he : f '' Set.range a = (s : Set S) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      simp [ha]
    · intro hy
      exact ⟨a ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, ha ⟨y, hy⟩⟩
  rw [he]
  exact hs
end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData
local instance {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) : IsAffine I.subscheme :=
  isAffine_of_isAffineHom I.subschemeι
set_option backward.isDefEq.respectTransparency false in
/-- Finite generators of an ideal on an affine closed subscheme extend to the ambient scheme. -/
lemma exists_fg_comap_eq_of_affine {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) (K : I.subscheme.IdealSheafData)
    (hK : (K.ideal ⟨⊤, isAffineOpen_top I.subscheme⟩).FG) :
    ∃ L : X.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      L.comap I.subschemeι = K := by
  obtain ⟨L, hL, he⟩ := Ideal.exists_fg_map_eq_of_surjective I.subschemeι.appTop.hom
    (I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩) _ hK
  refine ⟨ofIdealTop L, locallyOfFinitePresentation_subschemeι_of_fg _ ?_, ?_⟩
  · simpa using hL
  · apply ext_of_isAffine
    rw [ideal_comap_top]
    simpa using he
end AlgebraicGeometry.Scheme.IdealSheafData

namespace RingHom
/-- A surjective finitely presented ring map has finitely generated kernel. -/
lemma FinitePresentation.ker_fg_of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hfp : f.FinitePresentation) :
    (RingHom.ker f).FG := by
  algebraize [f]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (IsScalarTower.toAlgHom R R S) hf
end RingHom

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- An affine finitely presented closed immersion has a finitely generated defining ideal. -/
lemma fg_of_locallyOfFinitePresentation {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) [LocallyOfFinitePresentation I.subschemeι] :
    (I.ideal ⟨⊤, isAffineOpen_top X⟩).FG := by
  let : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  have hf := (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)
    (f := I.subschemeι)).mp inferInstance
  have hk := RingHom.FinitePresentation.ker_fg_of_surjective I.subschemeι.appTop.hom
    (I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩) hf
  change (RingHom.ker (I.subschemeι.app (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)).hom).FG at hk
  rwa [I.ker_subschemeι_app] at hk
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented closed subscheme of an arbitrary affine closed subscheme
extends to a finitely presented closed subscheme of the ambient affine scheme.
The equality is of ideal sheaves, retaining the scheme structure. -/
lemma exists_finitelyPresented_comap_eq_of_affine {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) (K : I.subscheme.IdealSheafData)
    [LocallyOfFinitePresentation K.subschemeι] :
    ∃ L : X.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      L.comap I.subschemeι = K := by
  let : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  exact exists_fg_comap_eq_of_affine I K (fg_of_locallyOfFinitePresentation K)
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented closed ideal has finite generators on every affine open. -/
lemma ideal_fg_of_locallyOfFinitePresentation {X : Scheme.{u}} (K : X.IdealSheafData)
    [LocallyOfFinitePresentation K.subschemeι] (U : X.affineOpens) : (K.ideal U).FG := by
  have hf := K.subschemeι.finitePresentation_appLE U.2 (U.2.preimage K.subschemeι) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hf
  have hk := RingHom.FinitePresentation.ker_fg_of_surjective (K.subschemeι.app U).hom
    (K.subschemeι_app_surjective U) hf
  rwa [K.ker_subschemeι_app] at hk

set_option backward.isDefEq.respectTransparency false in
/-- Over a quasi-compact scheme, a finitely presented ideal contained in a
directed supremum is already contained in one stage. -/
lemma exists_le_of_directed_iSup_of_locallyOfFinitePresentation
    {X : Scheme.{u}} [CompactSpace X] (K : X.IdealSheafData)
    [LocallyOfFinitePresentation K.subschemeι] {J : Type v} [Nonempty J]
    (F : J → X.IdealSheafData) (hF : Directed (· ≤ ·) F) (hK : K ≤ ⨆ j, F j) :
    ∃ j, K ≤ F j := by
  classical
  let C := X.affineCover.finiteSubcover
  have (i : C.I₀) : IsAffine (C.X i) := by
    dsimp [C, Scheme.OpenCover.finiteSubcover]
    infer_instance
  let U : C.I₀ → X.affineOpens := fun i ↦ ⟨(C.f i).opensRange, isAffineOpen_opensRange _⟩
  have hu : ⨆ i, (U i).1 = ⊤ := C.iSup_opensRange
  have hl (i : C.I₀) : ∃ j, K.ideal (U i) ≤ (F j).ideal (U i) := by
    let G := fun j ↦ (F j).ideal (U i)
    have hd : Directed (· ≤ ·) G := by
      intro a b
      obtain ⟨c, ha, hb⟩ := hF a b
      exact ⟨c, ha _, hb _⟩
    have hc := (Submodule.fg_iff_compact (K.ideal (U i))).mp (ideal_fg_of_locallyOfFinitePresentation K (U i))
    have hk : K.ideal (U i) ≤ ⨆ j, G j := by
      simpa [ideal_iSup] using hK (U i)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hc (Set.range G) (⨆ j, G j)
      (Set.range_nonempty G) hd.directedOn_range (isLUB_iSup) hk
    exact ⟨j, hj⟩
  choose j hj using hl
  obtain ⟨k, hk⟩ := hF.finset_le (Finset.univ.image j)
  refine ⟨k, le_of_iSup_eq_top U hu (fun i ↦ (hj i).trans ?_)⟩
  exact hk (j i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (U i)
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Extension followed by restriction recovers the ideal along a quasi-compact open immersion. -/
lemma comap_map_of_isOpenImmersion {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f] : (I.map f).comap f = I := by
  have H : IsPullback I.subschemeι (𝟙 I.subscheme) f (I.subschemeι ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  apply IdealSheafData.ext
  funext U
  rw [ideal_comap_of_isOpenImmersion]
  have hk := ker_ideal_of_isPullback_of_isOpenImmersion (I.subschemeι ≫ f)
    I.subschemeι (𝟙 _) f H U
  simpa [map, ker_subschemeι] using hk.symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to an open subscheme preserves intersections of ideal sheaves. -/
lemma comap_inf_of_isOpenImmersion {X Y : Scheme.{u}} (I J : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] : (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  apply IdealSheafData.ext
  funext U
  simp [ideal_comap_of_isOpenImmersion, Ideal.comap_inf]
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented ideal on a quasi-compact open of an affine scheme extends
to a finitely presented ambient ideal, inside any prescribed compatible ambient ideal. -/
lemma exists_fp_extension_le_of_open_affine {X Y : Scheme.{u}} [CompactSpace X] [IsAffine Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (K : X.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι]
    (J : Y.IdealSheafData) (hK : K ≤ J.comap f) :
    ∃ L : Y.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      L ≤ J ∧ L.comap f = K := by
  classical
  let B := K.map f ⊓ J
  have hB : B.comap f = K := by
    dsimp [B]
    rw [comap_inf_of_isOpenImmersion, comap_map_of_isOpenImmersion, inf_eq_left.mpr hK]
  let R := Γ(Y, ⊤)
  let b := B.ideal ⟨⊤, isAffineOpen_top Y⟩
  let A := {a : Ideal R // a.FG ∧ a ≤ b}
  let G : A → Y.IdealSheafData := fun a ↦ ofIdealTop a.1
  let : Nonempty A := ⟨⟨⊥, Submodule.fg_bot, bot_le⟩⟩
  have hd : Directed (· ≤ ·) G := by
    intro a c
    refine ⟨⟨a.1 ⊔ c.1, Submodule.FG.sup a.2.1 c.2.1, sup_le a.2.2 c.2.2⟩, ?_, ?_⟩
    · exact equivOfIsAffine.toOrderIso.symm.monotone le_sup_left
    · exact equivOfIsAffine.toOrderIso.symm.monotone le_sup_right
  have he : (⨆ a, G a) = B := by
    apply ext_of_isAffine
    simp only [ideal_iSup, iSup_apply]
    have hG (a : A) : (G a).ideal ⟨⊤, isAffineOpen_top Y⟩ = a.1 :=
      equivOfIsAffine.apply_symm_apply a.1
    simp only [hG]
    change (⨆ a : A, a.1) = b
    apply le_antisymm (iSup_le fun a ↦ a.2.2)
    intro x hx
    exact (le_iSup (fun a : A ↦ a.1)
      ⟨Ideal.span {x}, Submodule.fg_span_singleton x,
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)⟩) (Ideal.subset_span (by simp))
  have hdc : Directed (· ≤ ·) (fun a ↦ (G a).comap f) := by
    intro a c
    obtain ⟨b, hab, hcb⟩ := hd a c
    exact ⟨b, comap_mono f hab, comap_mono f hcb⟩
  have hsup : K ≤ ⨆ a, (G a).comap f := by
    rw [← (map_gc f).l_iSup, he, hB]
  obtain ⟨a, ha⟩ := exists_le_of_directed_iSup_of_locallyOfFinitePresentation K _ hdc hsup
  have hle : G a ≤ B := by
    apply le_of_isAffine
    simpa [G] using a.2.2
  refine ⟨G a, locallyOfFinitePresentation_subschemeι_of_fg _ ?_, hle.trans inf_le_right,
    (comap_mono f hle |>.trans hB.le).antisymm ha⟩
  simpa [G] using a.2.1
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Ideal extension commutes with open base change through the actual pullback square. -/
lemma comap_map_of_open_pullback {X U V W : Scheme.{u}}
    (f : U ⟶ X) (g : V ⟶ X) (q : W ⟶ U) (p : W ⟶ V)
    [IsOpenImmersion f] [QuasiCompact g] (H : IsPullback q p f g)
    (I : V.IdealSheafData) : (I.map g).comap f = (I.comap p).map q := by
  let r := (I.comapIso p).hom ≫ pullback.snd p I.subschemeι
  have hI : IsPullback (I.comap p).subschemeι r p I.subschemeι := by
    apply IsPullback.of_iso_pullback (i := I.comapIso p)
    · constructor
      dsimp [r]
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.comapIso_hom_fst]
    · exact I.comapIso_hom_fst p
    · rfl
  have hall : IsPullback ((I.comap p).subschemeι ≫ q) r f (I.subschemeι ≫ g) :=
    (hI.flip.paste_vert H.flip).flip
  apply IdealSheafData.ext
  funext A
  rw [ideal_comap_of_isOpenImmersion]
  have hk := ker_ideal_of_isPullback_of_isOpenImmersion (I.subschemeι ≫ g)
    ((I.comap p).subschemeι ≫ q) r f hall A
  exact hk.symm
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Finite presentation of a closed ideal can be checked on an open cover. -/
lemma locallyOfFinitePresentation_of_comap_openCover {X : Scheme.{u}}
    (K : X.IdealSheafData) (C : X.OpenCover)
    (h : ∀ i, LocallyOfFinitePresentation (K.comap (C.f i)).subschemeι) :
    LocallyOfFinitePresentation K.subschemeι := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFinitePresentation) C
  intro i
  let := h i
  have : LocallyOfFinitePresentation (pullback.fst (C.f i) K.subschemeι) := by
    rw [← K.comapIso_inv_subschemeι (C.f i)]
    infer_instance
  change LocallyOfFinitePresentation (pullback.snd K.subschemeι (C.f i))
  rw [← pullbackSymmetry_hom_comp_fst K.subschemeι (C.f i)]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Compatible finitely presented ideals glue across two quasi-compact open immersions,
retaining the bound by a prescribed ambient ideal and both exact restrictions. -/
lemma exists_fp_glue_le_of_open_cover {X U V : Scheme.{u}}
    (f : U ⟶ X) (g : V ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    [QuasiCompact f] [QuasiCompact g]
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (I : U.IdealSheafData) (J : V.IdealSheafData)
    [LocallyOfFinitePresentation I.subschemeι] [LocallyOfFinitePresentation J.subschemeι]
    (hcompat : I.comap (pullback.fst f g) = J.comap (pullback.snd f g))
    (A : X.IdealSheafData) (hI : I ≤ A.comap f) (hJ : J ≤ A.comap g) :
    ∃ K : X.IdealSheafData, LocallyOfFinitePresentation K.subschemeι ∧
      K ≤ A ∧ K.comap f = I ∧ K.comap g = J := by
  let K₀ := I.map f ⊓ J.map g
  have h₀f : K₀.comap f = I := by
    dsimp [K₀]
    rw [comap_inf_of_isOpenImmersion, comap_map_of_isOpenImmersion]
    apply inf_eq_left.mpr
    rw [comap_map_of_open_pullback f g _ _ (IsPullback.of_hasPullback f g)]
    exact le_map_iff_comap_le.mpr hcompat.le
  have h₀g : K₀.comap g = J := by
    dsimp [K₀]
    rw [comap_inf_of_isOpenImmersion, comap_map_of_isOpenImmersion]
    apply inf_eq_right.mpr
    rw [comap_map_of_open_pullback g f _ _ (IsPullback.of_hasPullback f g).flip]
    exact le_map_iff_comap_le.mpr hcompat.ge
  let K := K₀ ⊓ A
  have hKf : K.comap f = I := by
    rw [comap_inf_of_isOpenImmersion, h₀f, inf_eq_left.mpr hI]
  have hKg : K.comap g = J := by
    rw [comap_inf_of_isOpenImmersion, h₀g, inf_eq_left.mpr hJ]
  let objs : Bool → Scheme.{u} := fun b ↦ if b then U else V
  let arr : ∀ b, objs b ⟶ X := fun b ↦ by cases b; exact g; exact f
  let C : X.OpenCover :=
    { I₀ := Bool
      X := objs
      f := arr
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        constructor
        · intro x
          have hx : x ∈ Set.range f ∪ Set.range g := hcover.symm ▸ Set.mem_univ x
          rcases hx with hx | hx
          · exact ⟨true, hx⟩
          · exact ⟨false, hx⟩
        · intro b
          cases b <;> dsimp [arr] <;> infer_instance }
  refine ⟨K, locallyOfFinitePresentation_of_comap_openCover K C ?_, inf_le_right, hKf, hKg⟩
  intro b
  cases b
  · change LocallyOfFinitePresentation (K.comap g).subschemeι
    rw [hKg]
    infer_instance
  · change LocallyOfFinitePresentation (K.comap f).subschemeι
    rw [hKf]
    infer_instance
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Extend a finitely presented ideal across one additional affine open. -/
lemma extend_over_affine_union {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (W V : X.Opens) (hW : IsCompact (W : Set X)) (hV : IsAffineOpen V)
    (K : W.toScheme.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι]
    (A : X.IdealSheafData) (hK : K ≤ A.comap W.ι) :
    ∃ L : (W ⊔ V).toScheme.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      L ≤ A.comap (W ⊔ V).ι ∧ L.comap (X.homOfLE (show W ≤ W ⊔ V from le_sup_left)) = K := by
  let : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  let : IsAffine V.toScheme := hV
  let : QuasiSeparatedSpace (W ⊔ V).toScheme := quasiSeparatedSpace_of_quasiSeparated (W ⊔ V).ι
  let f := X.homOfLE (show W ≤ W ⊔ V from le_sup_left)
  let g := X.homOfLE (show V ≤ W ⊔ V from le_sup_right)
  let B := A.comap (W ⊔ V).ι
  have hK' : K ≤ B.comap f := by simpa [B, f, ← comap_comp] using hK
  let p := pullback.fst f g
  let q := pullback.snd f g
  have : LocallyOfFinitePresentation (K.comap p).subschemeι := by
    rw [← K.comapIso_hom_fst p]
    infer_instance
  have hkp : K.comap p ≤ (B.comap g).comap q := by
    rw [← comap_comp, ← pullback.condition, comap_comp]
    exact comap_mono p hK'
  obtain ⟨J, hJ, hJB, hJK⟩ := exists_fp_extension_le_of_open_affine q (K.comap p) (B.comap g) hkp
  let := hJ
  have hcover : Set.range f ∪ Set.range g = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    rcases x.2 with hx | hx
    · exact Or.inl ⟨⟨x.1, hx⟩, Subtype.ext (by simp [f])⟩
    · exact Or.inr ⟨⟨x.1, hx⟩, Subtype.ext (by simp [g])⟩
  obtain ⟨L, hL, hLB, hLK, _⟩ := exists_fp_glue_le_of_open_cover f g hcover K J hJK.symm B hK' hJB
  exact ⟨L, hL, hLB, hLK⟩
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented ideal on a quasi-compact open of a qcqs scheme extends
to a finitely presented ambient ideal inside a prescribed compatible ideal.
The restriction is an equality of ideal sheaves, not merely of supports. -/
lemma exists_fp_extension_le_of_qcqs {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (K : U.toScheme.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι]
    (A : X.IdealSheafData) (hK : K ≤ A.comap U.ι) :
    ∃ L : X.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      L ≤ A ∧ L.comap U.ι = K := by
  classical
  let C := X.affineCover.finiteSubcover
  have (i : C.I₀) : IsAffine (C.X i) := by
    dsimp [C, Scheme.OpenCover.finiteSubcover]
    infer_instance
  let V : C.I₀ → X.affineOpens := fun i ↦ ⟨(C.f i).opensRange, isAffineOpen_opensRange _⟩
  have extend (s : Finset C.I₀) :
      ∃ W : X.Opens, IsCompact (W : Set X) ∧
        ∃ (hUW : U ≤ W) (L : W.toScheme.IdealSheafData),
          LocallyOfFinitePresentation L.subschemeι ∧ L ≤ A.comap W.ι ∧
          L.comap (X.homOfLE hUW) = K ∧ ∀ i ∈ s, (V i).1 ≤ W := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨U, hU, le_rfl, K, inferInstance, hK, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨W, hW, hUW, L, hL, hLA, hLK, hVs⟩ := ih
      let := hL
      obtain ⟨L', hL', hL'A, hL'L⟩ := extend_over_affine_union W (V i).1 hW (V i).2 L A hLA
      refine ⟨W ⊔ (V i).1, hW.union (V i).2.isCompact, hUW.trans le_sup_left,
        L', hL', hL'A, ?_, ?_⟩
      · have h := congrArg (fun M : W.toScheme.IdealSheafData ↦ M.comap (X.homOfLE hUW)) hL'L
        rw [← comap_comp, Scheme.homOfLE_homOfLE, hLK] at h
        exact h
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_sup_right
        · exact (hVs j hj).trans le_sup_left
  obtain ⟨W, hW, hUW, L, hL, hLA, hLK, hV⟩ := extend Finset.univ
  have htop : W = ⊤ := by
    apply eq_top_iff.mpr
    rw [← C.iSup_opensRange]
    exact iSup_le fun i ↦ hV i (Finset.mem_univ i)
  subst W
  let := hL
  let e := (⊤ : X.Opens).ι
  let : IsIso e := inferInstanceAs (IsIso X.topIso.hom)
  let L' := L.comap (inv e)
  have hL' : LocallyOfFinitePresentation L'.subschemeι := by
    rw [← L.comapIso_hom_fst (inv e)]
    infer_instance
  have hbound : L' ≤ A := by
    have h := comap_mono (inv e) hLA
    simpa [e, ← comap_comp] using h
  have he : U.ι ≫ inv e = X.homOfLE hUW := by
    apply (cancel_mono e).mp
    simp [e]
  refine ⟨L', hL', hbound, ?_⟩
  dsimp [L']
  rw [← comap_comp, he, hLK]
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- Restricting an extended ideal back along a closed immersion recovers the ideal. -/
lemma comap_map_of_isClosedImmersion {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : X ⟶ Y) [IsClosedImmersion f] : (I.map f).comap f = I := by
  have H : IsPullback I.subschemeι (𝟙 I.subscheme) f (I.subschemeι ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  rw [map, ← ker_fst_of_isClosedImmersion (I.subschemeι ≫ f) f]
  rw [← Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom, H.isoPullback_hom_fst, ker_subschemeι]

set_option backward.isDefEq.respectTransparency false in
/-- Ideal-sheaf containment can be checked after restriction to an affine open cover. -/
lemma le_of_comap_affine_cover {X : Scheme.{u}} {I J : X.IdealSheafData}
    {ι : Type v} (U : ι → X.affineOpens) (hU : ⨆ i, (U i).1 = ⊤)
    (h : ∀ i, I.comap (U i).1.ι ≤ J.comap (U i).1.ι) : I ≤ J := by
  apply le_of_iSup_eq_top U hU
  intro i
  let : IsAffine (U i).1.toScheme := (U i).2
  have ht := h i ⟨⊤, isAffineOpen_top (U i).1.toScheme⟩
  rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at ht
  have he := (Ideal.comap_le_comap_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso ((U i).1.ι.appIso ⊤).inv).2 _ _).mp ht
  have hEq : (⟨(U i).1.ι ''ᵁ ⊤, (isAffineOpen_top (U i).1.toScheme).image_of_isOpenImmersion (U i).1.ι⟩ : X.affineOpens) = U i := by
    apply Subtype.ext
    simp [Scheme.Hom.image_top_eq_opensRange]
  exact Eq.mp (congrArg (fun V : X.affineOpens ↦ I.ideal V ≤ J.ideal V) hEq) he
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- On a qcqs scheme, every ideal is the supremum of its finitely presented subideals. -/
lemma iSup_fp_subideals {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (A : X.IdealSheafData) :
    (⨆ L : {L : X.IdealSheafData // LocallyOfFinitePresentation L.subschemeι ∧ L ≤ A}, L.1) = A := by
  let B := {L : X.IdealSheafData // LocallyOfFinitePresentation L.subschemeι ∧ L ≤ A}
  let S : X.IdealSheafData := ⨆ L : B, L.1
  apply le_antisymm (iSup_le fun L ↦ L.2.2)
  apply le_of_comap_affine_cover (fun U : X.affineOpens ↦ U) (iSup_affineOpens_eq_top X)
  intro U
  let : IsAffine U.1.toScheme := U.2
  apply le_of_isAffine
  intro x hx
  let a : Ideal Γ(U.1.toScheme, ⊤) := Ideal.span {x}
  let K : U.1.toScheme.IdealSheafData := ofIdealTop a
  have hK : LocallyOfFinitePresentation K.subschemeι :=
    locallyOfFinitePresentation_subschemeι_of_fg K (by
      change (equivOfIsAffine (equivOfIsAffine.symm a)).FG
      rw [equivOfIsAffine.apply_symm_apply]
      exact Submodule.fg_span_singleton x)
  have hKA : K ≤ A.comap U.1.ι := by
    apply le_of_isAffine
    change equivOfIsAffine (equivOfIsAffine.symm a) ≤ _
    rw [equivOfIsAffine.apply_symm_apply]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let := hK
  obtain ⟨L, hL, hLA, hLK⟩ := exists_fp_extension_le_of_qcqs U.1 U.2.isCompact K A hKA
  have hl : L ≤ S := le_iSup (fun L : B ↦ L.1) ⟨L, hL, hLA⟩
  have hk : K ≤ S.comap U.1.ι := by
    rw [← hLK]
    exact comap_mono _ hl
  apply hk ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  change x ∈ equivOfIsAffine (equivOfIsAffine.symm a)
  rw [equivOfIsAffine.apply_symm_apply]
  exact Ideal.subset_span (by simp)
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- The intersection of two finitely presented closed subschemes is finitely presented. -/
lemma locallyOfFinitePresentation_sup {X : Scheme.{u}} (I J : X.IdealSheafData)
    [LocallyOfFinitePresentation I.subschemeι] [LocallyOfFinitePresentation J.subschemeι] :
    LocallyOfFinitePresentation (I ⊔ J).subschemeι := by
  let := locallyOfFinitePresentation_sup_inclusion I J
  have he : inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ I.subschemeι =
      (I ⊔ J).subschemeι := by simp
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented ideal on a closed subscheme of a qcqs scheme extends to the ambient scheme. -/
lemma exists_finitelyPresented_comap_eq_of_qcqs {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (I : X.IdealSheafData)
    (K : I.subscheme.IdealSheafData) [LocallyOfFinitePresentation K.subschemeι] :
    ∃ L : X.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧ L.comap I.subschemeι = K := by
  let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  let A := K.map I.subschemeι
  let B := {L : X.IdealSheafData // LocallyOfFinitePresentation L.subschemeι ∧ L ≤ A}
  let : Nonempty B := ⟨⟨⊥, inferInstance, bot_le⟩⟩
  have hd : Directed (· ≤ ·) (fun L : B ↦ L.1.comap I.subschemeι) := by
    intro L M
    let := L.2.1
    let := M.2.1
    refine ⟨⟨L.1 ⊔ M.1, locallyOfFinitePresentation_sup _ _, sup_le L.2.2 M.2.2⟩,
      comap_mono _ le_sup_left, comap_mono _ le_sup_right⟩
  have he : A.comap I.subschemeι = K := comap_map_of_isClosedImmersion K _
  have hs : K ≤ ⨆ L : B, L.1.comap I.subschemeι := by
    rw [← (map_gc I.subschemeι).l_iSup, iSup_fp_subideals A, he]
  obtain ⟨L, hL⟩ := exists_le_of_directed_iSup_of_locallyOfFinitePresentation K _ hd hs
  exact ⟨L.1, L.2.1, (comap_mono _ L.2.2 |>.trans he.le).antisymm hL⟩
end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
/-- A compact open in a qcqs scheme has a finitely presented closed complement. -/
lemma exists_finitelyPresented_complement_of_qcqs {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ L : X.IdealSheafData, LocallyOfFinitePresentation L.subschemeι ∧
      (L.support : Set X) = (U : Set X)ᶜ := by
  let A := vanishingIdeal U.compl
  have hA : A.comap U.ι = ⊤ := by
    apply (support_eq_bot_iff _).mp
    apply SetLike.coe_injective
    ext x
    simp [support_comap, A]
  obtain ⟨L, hL, hLA, hLU⟩ := exists_fp_extension_le_of_qcqs U hU ⊤ A (by rw [hA])
  refine ⟨L, hL, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx hxU
    have h : (⟨x, hxU⟩ : U) ∈ (L.comap U.ι).support := by
      rw [support_comap]
      exact hx
    rw [hLU, support_top] at h
    exact h
  · exact (le_support_iff_le_vanishingIdeal.mpr hLA)
end AlgebraicGeometry.Scheme.IdealSheafData

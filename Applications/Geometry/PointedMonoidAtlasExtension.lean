import Applications.Geometry.PointedMonoidBaseExtension

/-! # Intrinsic atlas descent for contracted-ring extension

Contraction and the images of extended open immersions control the intersections
used in intrinsic atlas diagrams.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf AlgebraicGeometry
universe u
namespace PointedMonoidBaseExtension.OpenPresentation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Prime contraction restricted to an affine-open presentation. -/
def specialization (X : OpenPresentation.{u}) (q : X.ordinary) : X.toScheme :=
  ⟨contraction X.monoid q.val, q.property⟩

theorem continuous_specialization (X : OpenPresentation.{u}) : Continuous X.specialization :=
  ((continuous_contraction X.monoid).comp continuous_subtype_val).subtype_mk _

/-- Contraction commutes with the actual principal chart inclusions. -/
theorem specialization_principalι (X : OpenPresentation.{u}) (a : X.Principal)
    (q : X.principalObj a) :
    X.specialization (X.principalι a q) =
      (X.monoidPrincipalι a).toHom.hom.base
        (contraction (Localization (Submonoid.powers a.val)) q) := by
  apply Subtype.ext
  have ho := congrArg (fun f => f q) (X.principalι_ι a)
  change (X.principalι a q).val = affineMap (PointedMonoidLocalization.of (Submonoid.powers a.val)) q at ho
  have hm := congrArg (fun f => f.toHom.hom.base
    (contraction (Localization (Submonoid.powers a.val)) q)) (X.monoidPrincipalι_ι a)
  change ((X.monoidPrincipalι a).toHom.hom.base _).val =
    PointedMonoidSpectrum.comap (PointedMonoidLocalization.of (Submonoid.powers a.val)) _ at hm
  exact (congrArg (contraction X.monoid) ho).trans ((contraction_natural _ q).trans hm.symm)

/-- The recovered local monoid map gives natural contraction on each chart. -/
theorem specialization_chartMap {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (a : X.Principal) (q : X.principalObj a) :
    Y.specialization (chartMap F a q) = F.toHom.hom.base
      ((X.monoidPrincipalι a).toHom.hom.base
        (contraction (Localization (Submonoid.powers a.val)) q)) := by
  apply Subtype.ext
  have ho := congrArg (fun f => f q) (chartMap_ι F a)
  change (chartMap F a q).val = affineMap (chartMonoidMap F a) q at ho
  have hm := congrArg (fun f => f.toHom.hom.base
    (contraction (Localization (Submonoid.powers a.val)) q)) (chartMonoidMap_spec F a)
  change PointedMonoidSpectrum.comap (chartMonoidMap F a) _ =
    (F.toHom.hom.base ((X.monoidPrincipalι a).toHom.hom.base _)).val at hm
  exact (congrArg (contraction Y.monoid) ho).trans ((contraction_natural _ q).trans hm)

/-- Contraction is natural for all intrinsic morphisms between the presentations. -/
theorem specialization_natural {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    (q : X.ordinary) : Y.specialization (map F q) = F.toHom.hom.base (X.specialization q) := by
  obtain ⟨a, r, rfl⟩ := X.principal_jointly_surjective q
  have h := congrArg (fun f => f r) (principalι_map F a)
  change map F (X.principalι a r) = chartMap F a r at h
  rw [h, specialization_chartMap, specialization_principalι]

/-- The intrinsic inclusion has precisely its defining open as image. -/
theorem inclusion_range (A : PointedCommMonCat.{u}) (U V : Opens (space A)) (h : U ≤ V) :
    Set.range (inclusion A U V h).toHom.hom.base = {q | q.val ∈ U} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    have hp := congrArg (fun f => f.toHom.hom.base p) (inclusion_ι A U V h)
    change ((inclusion A U V h).toHom.hom.base p).val = p.val at hp
    change ((inclusion A U V h).toHom.hom.base p).val ∈ U
    exact hp.symm ▸ p.property
  · intro hq
    refine ⟨⟨q.val, hq⟩, Subtype.ext ?_⟩
    exact congrArg (fun f => f.toHom.hom.base ⟨q.val, hq⟩) (inclusion_ι A U V h)

/-- The ordinary inclusion image is the contraction inverse image of the intrinsic open. -/
theorem map_inclusion_range (A : PointedCommMonCat.{u}) (U V : Opens (space A)) (h : U ≤ V) :
    Set.range (map (inclusion A U V h)) =
      {q | ((⟨A, V⟩ : OpenPresentation).specialization q).val ∈ U} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    have hp := congrArg (fun f => f p) (map_inclusion_ι A U V h)
    change (map (inclusion A U V h) p).val = p.val at hp
    change contraction A (map (inclusion A U V h) p).val ∈ U
    rw [hp]
    exact p.property
  · intro hq
    refine ⟨⟨q.val, hq⟩, Subtype.ext ?_⟩
    exact congrArg (fun f => f ⟨q.val, hq⟩) (map_inclusion_ι A U V h)

/-- Ring extension sends the image of every intrinsic open immersion to its
contraction inverse image. This is a derived image comparison. -/
theorem map_range {X Y : OpenPresentation.{u}} (F : X.toScheme ⟶ Y.toScheme)
    [SheafedSpace.IsOpenImmersion F.toHom] :
    Set.range (map F) = Y.specialization ⁻¹' Set.range F.toHom.hom.base := by
  obtain ⟨W, hW, e, he⟩ := exists_inclusion_factor F
  have hordinary : Set.range (map F) = Set.range (map (inclusion Y.monoid W Y.opens hW)) := by
    rw [← he, map_comp]
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨map e.hom p, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨r, hr⟩ := (AlgebraicGeometry.Scheme.homeoOfIso (mapIso e)).surjective p
      exact ⟨r, congrArg (map (inclusion Y.monoid W Y.opens hW)) hr⟩
  have hintrinsic : Set.range F.toHom.hom.base =
      Set.range (inclusion Y.monoid W Y.opens hW).toHom.hom.base := by
    rw [← he]
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨e.hom.toHom.hom.base p, rfl⟩
    · rintro ⟨p, rfl⟩
      refine ⟨e.inv.toHom.hom.base p, ?_⟩
      have hp := congrArg (fun f => f.toHom.hom.base p) e.inv_hom_id
      change e.hom.toHom.hom.base (e.inv.toHom.hom.base p) = p at hp
      exact congrArg (inclusion Y.monoid W Y.opens hW).toHom.hom.base hp
  rw [hordinary, hintrinsic, map_inclusion_range, inclusion_range]
  rfl

/-- A square whose intrinsic images form an open intersection extends to an
actual ordinary pullback square. -/
theorem map_isPullback {U V X Y : OpenPresentation.{u}}
    (g : U.toScheme ⟶ V.toScheme) (iU : U.toScheme ⟶ X.toScheme)
    (iV : V.toScheme ⟶ Y.toScheme) (f : X.toScheme ⟶ Y.toScheme)
    [SheafedSpace.IsOpenImmersion iU.toHom] [SheafedSpace.IsOpenImmersion iV.toHom]
    (h : iU ≫ f = g ≫ iV)
    (hr : f.toHom.hom.base ⁻¹' Set.range iV.toHom.hom.base = Set.range iU.toHom.hom.base) :
    IsPullback (map g) (map iU) (map iV) (map f) := by
  apply AlgebraicGeometry.IsOpenImmersion.isPullback
  · rw [← map_comp, ← map_comp, h]
  · apply Opens.ext
    ext q
    change map f q ∈ Set.range (map iV) ↔ q ∈ Set.range (map iU)
    rw [map_range, map_range]
    change Y.specialization (map f q) ∈ Set.range iV.toHom.hom.base ↔
      X.specialization q ∈ Set.range iU.toHom.hom.base
    rw [specialization_natural, ← hr]
    rfl

end PointedMonoidBaseExtension.OpenPresentation


namespace PointedMonoidScheme.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The intrinsic map induced by an inclusion of open subsets. -/
def homOfLE (X : Scheme.{u}) (U V : Opens X) (h : U ≤ V) : X.restrict U ⟶ X.restrict V := by
  have hr : Set.range (X.ofRestrict U).toHom.hom.base ⊆
      Set.range (X.ofRestrict V).toHom.hom.base := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨q.val, h q.property⟩, rfl⟩
  exact ⟨PointedMonoidScheme.liftOpen (X.ofRestrict V).toHom (X.ofRestrict U).toHom hr,
    PointedMonoidScheme.isLocal_liftOpen _ _ hr (X.ofRestrict U).isLocal⟩

@[simp] theorem homOfLE_ι (X : Scheme.{u}) (U V : Opens X) (h : U ≤ V) :
    X.homOfLE U V h ≫ X.ofRestrict V = X.ofRestrict U :=
  Hom.ext (PointedMonoidScheme.liftOpen_fac _ _ _)

instance homOfLE_isOpenImmersion (X : Scheme.{u}) (U V : Opens X) (h : U ≤ V) :
    SheafedSpace.IsOpenImmersion (X.homOfLE U V h).toHom := by
  change SheafedSpace.IsOpenImmersion (PointedMonoidScheme.liftOpen _ _ _)
  infer_instance

@[simp] theorem homOfLE_apply (X : Scheme.{u}) (U V : Opens X) (h : U ≤ V) (p : X.restrict U) :
    (X.homOfLE U V h).toHom.hom.base p = ⟨p.val, h p.property⟩ := by
  apply Subtype.ext
  exact congrArg (fun f => f.toHom.hom.base p) (X.homOfLE_ι U V h)

@[simp] theorem homOfLE_refl (X : Scheme.{u}) (U : Opens X) : X.homOfLE U U le_rfl = 𝟙 _ := by
  apply Hom.ext
  apply (cancel_mono (X.ofRestrict U).toHom).mp
  exact (congrArg Hom.toHom (X.homOfLE_ι U U le_rfl)).trans (Category.id_comp _).symm

@[simp] theorem homOfLE_trans (X : Scheme.{u}) (U V W : Opens X) (hUV : U ≤ V) (hVW : V ≤ W) :
    X.homOfLE U V hUV ≫ X.homOfLE V W hVW = X.homOfLE U W (hUV.trans hVW) := by
  apply Hom.ext
  apply (cancel_mono (X.ofRestrict W).toHom).mp
  have h₁ := congrArg Hom.toHom (X.homOfLE_ι U V hUV)
  have h₂ := congrArg Hom.toHom (X.homOfLE_ι V W hVW)
  have h₃ := congrArg Hom.toHom (X.homOfLE_ι U W (hUV.trans hVW))
  change (X.homOfLE U V hUV).toHom ≫ (X.ofRestrict V).toHom = _ at h₁
  change (X.homOfLE V W hVW).toHom ≫ (X.ofRestrict W).toHom = _ at h₂
  change (X.homOfLE U W (hUV.trans hVW)).toHom ≫ (X.ofRestrict W).toHom = _ at h₃
  change ((X.homOfLE U V hUV).toHom ≫ (X.homOfLE V W hVW).toHom) ≫ _ = _
  rw [Category.assoc, h₂, h₁, h₃]

end PointedMonoidScheme.Scheme

namespace PointedMonoidScheme.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The image open of an intrinsic open immersion. -/
def openRange {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : SheafedSpace.IsOpenImmersion f.toHom] : Opens Y :=
  ⟨Set.range f.toHom.hom.base, hf.base_open.isOpen_range⟩

/-- An intrinsic open immersion identifies its source with the actual restricted image. -/
def isoOpenRange {X Y : Scheme.{u}} (f : X ⟶ Y) [SheafedSpace.IsOpenImmersion f.toHom] :
    X ≅ Y.restrict (openRange f) :=
  PointedMonoidBaseExtension.OpenPresentation.openIsoOfRangeEq f (Y.ofRestrict (openRange f)) (by
    ext p
    exact ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, fun ⟨q, hq⟩ => hq ▸ q.property⟩)

@[simp] theorem isoOpenRange_hom_ι {X Y : Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] : (isoOpenRange f).hom ≫ Y.ofRestrict (openRange f) = f :=
  PointedMonoidBaseExtension.OpenPresentation.openIsoOfRangeEq_hom_fac _ _ _

end PointedMonoidScheme.Scheme

namespace PointedMonoidScheme.Scheme
instance isIso_toHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : IsIso f.toHom :=
  inferInstanceAs (IsIso (PointedMonoidScheme.Scheme.forget.map f))
end PointedMonoidScheme.Scheme

namespace PointedMonoidScheme.Scheme
instance doubleι_isOpenImmersion (X : Scheme.{u}) (U : Opens X) (b : Bool) :
    SheafedSpace.IsOpenImmersion (X.doubleι U b).toHom :=
  SheafedSpace.GlueData.ιIsOpenImmersion (X.doubleData U) ⟨b⟩
end PointedMonoidScheme.Scheme

namespace PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open PointedMonoidBaseExtension

/-- Affineness of an intrinsic open is an existence property, without a chosen chart. -/
def IsAffineOpen (X : PointedMonoidScheme.Scheme.{u}) (U : Opens X) : Prop :=
  ∃ A : PointedCommMonCat.{u}, Nonempty (PointedMonoidScheme.Scheme.affine A ≅ X.restrict U)

/-- The canonical small index of affine opens of an intrinsic scheme. -/
abbrev Chart (X : PointedMonoidScheme.Scheme.{u}) := {U : Opens X // IsAffineOpen X U}

namespace Chart
variable {X : PointedMonoidScheme.Scheme.{u}}

/-- An internal choice of an affine coordinate monoid for an intrinsic affine open. -/
def monoid (i : Chart X) : PointedCommMonCat.{u} := Classical.choose i.property

/-- The chosen coordinates identify the affine with the actual intrinsic restricted open. -/
def iso (i : Chart X) : PointedMonoidScheme.Scheme.affine i.monoid ≅ X.restrict i.val :=
  Classical.choice (Classical.choose_spec i.property)

/-- The presentation used only inside the extension construction. -/
def presentation (i : Chart X) : OpenPresentation.{u} := ⟨i.monoid, ⊤⟩

def presentationIso (i : Chart X) : i.presentation.toScheme ≅ X.restrict i.val :=
  (PointedMonoidScheme.Scheme.affine i.monoid).restrictTopIso ≪≫ i.iso

/-- Chart transitions are the actual intrinsic inclusion maps in the chosen coordinates. -/
def transition (i j : Chart X) (h : i ≤ j) : i.presentation.toScheme ⟶ j.presentation.toScheme :=
  i.presentationIso.hom ≫ X.homOfLE i.val j.val h ≫ j.presentationIso.inv

@[simp] theorem transition_refl (i : Chart X) : i.transition i le_rfl = 𝟙 _ := by
  simp [transition]

@[simp] theorem transition_trans (i j k : Chart X) (hij : i ≤ j) (hjk : j ≤ k) :
    i.transition j hij ≫ j.transition k hjk = i.transition k (hij.trans hjk) := by
  simp only [transition, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (X.homOfLE i.val j.val hij), PointedMonoidScheme.Scheme.homOfLE_trans]

instance transition_isOpenImmersion (i j : Chart X) (h : i ≤ j) :
    SheafedSpace.IsOpenImmersion (i.transition j h).toHom := by
  change SheafedSpace.IsOpenImmersion
    (i.presentationIso.hom.toHom ≫ (X.homOfLE i.val j.val h).toHom ≫ j.presentationIso.inv.toHom)
  infer_instance

/-- The chosen affine-open presentation maps to its actual open in the intrinsic scheme. -/
def embedding (i : Chart X) : i.presentation.toScheme ⟶ X :=
  i.presentationIso.hom ≫ X.ofRestrict i.val

instance embedding_isOpenImmersion (i : Chart X) :
    SheafedSpace.IsOpenImmersion i.embedding.toHom := by
  change SheafedSpace.IsOpenImmersion (i.presentationIso.hom.toHom ≫ (X.ofRestrict i.val).toHom)
  infer_instance

@[simp] theorem transition_embedding (i j : Chart X) (h : i ≤ j) :
    i.transition j h ≫ j.embedding = i.embedding := by
  simp only [transition, embedding, Category.assoc, Iso.inv_hom_id_assoc]
  rw [PointedMonoidScheme.Scheme.homOfLE_ι]

/-- The chosen coordinates cover precisely their intrinsic indexing open. -/
theorem embedding_range (i : Chart X) : Set.range i.embedding.toHom.hom.base = i.val := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (i.presentationIso.hom.toHom.hom.base p).property
  · intro hx
    refine ⟨i.presentationIso.inv.toHom.hom.base ⟨x, hx⟩, ?_⟩
    have h := congrArg (fun f => f.toHom.hom.base ⟨x, hx⟩) i.presentationIso.inv_hom_id
    exact congrArg Subtype.val h

/-- Transition images are the intrinsic source open inside target coordinates. -/
theorem transition_range (i j : Chart X) (h : i ≤ j) :
    Set.range (i.transition j h).toHom.hom.base = j.embedding.toHom.hom.base ⁻¹' i.val := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    have hp := congrArg (fun f => f.toHom.hom.base p) (i.transition_embedding j h)
    change j.embedding.toHom.hom.base ((i.transition j h).toHom.hom.base p) =
      i.embedding.toHom.hom.base p at hp
    change j.embedding.toHom.hom.base ((i.transition j h).toHom.hom.base p) ∈ i.val
    rw [hp]
    exact i.embedding_range.le ⟨p, rfl⟩
  · intro hq
    obtain ⟨p, hp⟩ := i.embedding_range.ge hq
    refine ⟨p, (embedding_isOpenImmersion j).base_open.injective ?_⟩
    exact (congrArg (fun f => f.toHom.hom.base p) (i.transition_embedding j h)).trans hp

end Chart

/-- The diagram uses every affine open and its actual inclusion morphisms. -/
def chartDiagram (X : PointedMonoidScheme.Scheme.{u}) : Chart X ⥤ AffineOpen.{u} where
  obj i := i.presentation
  map h := InducedCategory.homMk (Chart.transition _ _ h.le)
  map_id i := InducedCategory.hom_ext (Chart.transition_refl i)
  map_comp f g := InducedCategory.hom_ext (Chart.transition_trans _ _ _ f.le g.le).symm

/-- The ordinary affine chart diagram obtained from the proved affine-open extension functor. -/
def ordinaryDiagram (X : PointedMonoidScheme.Scheme.{u}) : Chart X ⥤ AlgebraicGeometry.Scheme.{u} :=
  chartDiagram X ⋙ affineOpenFunctor

instance ordinaryDiagram_map_isOpenImmersion (X : PointedMonoidScheme.Scheme.{u})
    {i j : Chart X} (h : i ⟶ j) : AlgebraicGeometry.IsOpenImmersion ((ordinaryDiagram X).map h) := by
  change AlgebraicGeometry.IsOpenImmersion (OpenPresentation.map (i.transition j h.le))
  infer_instance

/-- Affine opens form a basis of the intrinsic scheme topology. -/
theorem exists_chart_subset (X : PointedMonoidScheme.Scheme.{u}) (U : Opens X)
    (x : X) (hx : x ∈ U) : ∃ i : Chart X, x ∈ i.val ∧ i.val ≤ U := by
  obtain ⟨A, f, hf, p, hp⟩ := (X.restrict U).locallyAffine ⟨x, hx⟩
  have := hf
  let f' : PointedMonoidScheme.Scheme.affine A ⟶ X.restrict U :=
    ⟨f, PointedMonoidScheme.isLocal_of_openImmersion f⟩
  let g := f' ≫ X.ofRestrict U
  have : SheafedSpace.IsOpenImmersion g.toHom := by
    change SheafedSpace.IsOpenImmersion (f ≫ (X.ofRestrict U).toHom)
    infer_instance
  let i : Chart X := ⟨PointedMonoidScheme.Scheme.openRange g,
    A, ⟨PointedMonoidScheme.Scheme.isoOpenRange g⟩⟩
  refine ⟨i, ⟨p, ?_⟩, ?_⟩
  · exact congrArg Subtype.val hp
  · rintro _ ⟨q, rfl⟩
    exact (f.hom.base q).property

namespace Chart
variable {X : PointedMonoidScheme.Scheme.{u}}

/-- Contraction of an ordinary chart point to the underlying intrinsic scheme. -/
def contraction (i : Chart X) (q : (ordinaryDiagram X).obj i) : X :=
  i.embedding.toHom.hom.base (i.presentation.specialization q)

theorem contraction_mem (i : Chart X) (q : (ordinaryDiagram X).obj i) : i.contraction q ∈ i.val :=
  i.embedding_range.le ⟨_, rfl⟩

/-- Contraction is compatible with the ordinary atlas transition maps. -/
theorem contraction_natural {i j : Chart X} (h : i ⟶ j) (q : (ordinaryDiagram X).obj i) :
    j.contraction ((ordinaryDiagram X).map h q) = i.contraction q := by
  change j.embedding.toHom.hom.base
    (j.presentation.specialization (OpenPresentation.map (i.transition j h.le) q)) = _
  rw [OpenPresentation.specialization_natural]
  exact congrArg (fun f => f.toHom.hom.base (i.presentation.specialization q))
    (i.transition_embedding j h.le)

/-- Transition images in the ordinary diagram are exactly inverse images of
intrinsic affine opens under contraction. -/
theorem ordinary_transition_range {i j : Chart X} (h : i ⟶ j) :
    Set.range ((ordinaryDiagram X).map h) = j.contraction ⁻¹' i.val := by
  change Set.range (OpenPresentation.map (i.transition j h.le)) = _
  rw [OpenPresentation.map_range, transition_range]
  rfl

end Chart

/-- The ordinary affine-open diagram is locally directed because intrinsic
affine opens refine intersections and the proved image formula lifts their points. -/
instance ordinaryDiagram_isLocallyDirected (X : PointedMonoidScheme.Scheme.{u}) :
    (ordinaryDiagram X ⋙ AlgebraicGeometry.Scheme.forget).IsLocallyDirected where
  cond := by
    intro i j k fi fj xi xj he
    change (ordinaryDiagram X).map fi xi = (ordinaryDiagram X).map fj xj at he
    let p := k.contraction ((ordinaryDiagram X).map fi xi)
    have hpi : p ∈ i.val := by
      change k.contraction ((ordinaryDiagram X).map fi xi) ∈ i.val
      rw [Chart.contraction_natural]
      exact i.contraction_mem xi
    have hpj : p ∈ j.val := by
      change k.contraction ((ordinaryDiagram X).map fi xi) ∈ j.val
      rw [he, Chart.contraction_natural]
      exact j.contraction_mem xj
    obtain ⟨l, hlp, hli⟩ := exists_chart_subset X (i.val ⊓ j.val) p ⟨hpi, hpj⟩
    let li : l ⟶ i := homOfLE (hli.trans inf_le_left)
    let lj : l ⟶ j := homOfLE (hli.trans inf_le_right)
    have hr : (ordinaryDiagram X).map fi xi ∈ Set.range ((ordinaryDiagram X).map (li ≫ fi)) :=
      (Chart.ordinary_transition_range (li ≫ fi)).ge hlp
    obtain ⟨z, hz⟩ := hr
    refine ⟨l, li, lj, z, ?_, ?_⟩
    · apply ((ordinaryDiagram X).map fi).isOpenEmbedding.injective
      change (ordinaryDiagram X).map fi ((ordinaryDiagram X).map li z) = _
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← Functor.map_comp]
      exact hz
    · apply ((ordinaryDiagram X).map fj).isOpenEmbedding.injective
      change (ordinaryDiagram X).map fj ((ordinaryDiagram X).map lj z) = _
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← Functor.map_comp]
      have hc : lj ≫ fj = li ≫ fi := Subsingleton.elim _ _
      rw [hc]
      exact hz.trans he

/-- The ordinary scheme obtained by gluing all intrinsic affine opens. -/
def extension (X : PointedMonoidScheme.Scheme.{u}) : AlgebraicGeometry.Scheme.{u} :=
  colimit (ordinaryDiagram X)

/-- Actual open chart maps into the intrinsic atlas extension. -/
def chartι (X : PointedMonoidScheme.Scheme.{u}) (i : Chart X) :
    (ordinaryDiagram X).obj i ⟶ extension X := colimit.ι (ordinaryDiagram X) i

instance chartι_isOpenImmersion (X : PointedMonoidScheme.Scheme.{u}) (i : Chart X) :
    AlgebraicGeometry.IsOpenImmersion (chartι X i) := by
  unfold chartι
  infer_instance

/-- The charts jointly cover the actual ordinary colimit scheme. -/
def chartCover (X : PointedMonoidScheme.Scheme.{u}) : (extension X).OpenCover :=
  AlgebraicGeometry.Scheme.IsLocallyDirected.openCover (ordinaryDiagram X)

/-- The affine-open extension receives its canonical intrinsic affine-chart diagram. -/
def presentationCocone (P : OpenPresentation.{u}) : Cocone (ordinaryDiagram P.toScheme) where
  pt := P.ordinary
  ι.app i := OpenPresentation.map i.embedding
  ι.naturality {i j} h := by
    change OpenPresentation.map (i.transition j h.le) ≫ OpenPresentation.map j.embedding =
      OpenPresentation.map i.embedding ≫ 𝟙 _
    rw [Category.comp_id, ← OpenPresentation.map_comp, Chart.transition_embedding]

/-- The canonical comparison from global atlas gluing to an affine-open extension. -/
def presentationComparison (P : OpenPresentation.{u}) : extension P.toScheme ⟶ P.ordinary :=
  colimit.desc (ordinaryDiagram P.toScheme) (presentationCocone P)

@[simp] theorem chartι_presentationComparison (P : OpenPresentation.{u}) (i : Chart P.toScheme) :
    chartι P.toScheme i ≫ presentationComparison P = OpenPresentation.map i.embedding :=
  colimit.ι_desc _ _

theorem presentationComparison_surjective (P : OpenPresentation.{u}) :
    Function.Surjective (presentationComparison P) := by
  intro q
  obtain ⟨i, hi, _⟩ := exists_chart_subset P.toScheme ⊤ (P.specialization q) trivial
  have hr : q ∈ Set.range (OpenPresentation.map i.embedding) := by
    rw [OpenPresentation.map_range, Chart.embedding_range]
    exact hi
  obtain ⟨r, hr⟩ := hr
  exact ⟨chartι P.toScheme i r,
    (congrArg (fun f => f r) (chartι_presentationComparison P i)).trans hr⟩

/-- Common affine refinements identify any two chart points with the same image. -/
theorem presentationComparison_injective (P : OpenPresentation.{u}) :
    Function.Injective (presentationComparison P) := by
  intro x y hxy
  obtain ⟨i, xi, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
    (ordinaryDiagram P.toScheme) x
  obtain ⟨j, xj, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
    (ordinaryDiagram P.toScheme) y
  have hi := congrArg (fun f => f xi) (chartι_presentationComparison P i)
  have hj := congrArg (fun f => f xj) (chartι_presentationComparison P j)
  have he : OpenPresentation.map i.embedding xi = OpenPresentation.map j.embedding xj :=
    hi.symm.trans (hxy.trans hj)
  let p := P.specialization (OpenPresentation.map i.embedding xi)
  have hpi : p ∈ i.val := by
    change P.specialization (OpenPresentation.map i.embedding xi) ∈ i.val
    rw [OpenPresentation.specialization_natural]
    exact i.contraction_mem xi
  have hpj : p ∈ j.val := by
    change P.specialization (OpenPresentation.map i.embedding xi) ∈ j.val
    rw [he, OpenPresentation.specialization_natural]
    exact j.contraction_mem xj
  obtain ⟨l, hlp, hli⟩ := exists_chart_subset P.toScheme (i.val ⊓ j.val) p ⟨hpi, hpj⟩
  let li : l ⟶ i := homOfLE (hli.trans inf_le_left)
  let lj : l ⟶ j := homOfLE (hli.trans inf_le_right)
  have hr : OpenPresentation.map i.embedding xi ∈ Set.range (OpenPresentation.map l.embedding) := by
    rw [OpenPresentation.map_range, Chart.embedding_range]
    exact hlp
  obtain ⟨z, hz⟩ := hr
  have hzi : (ordinaryDiagram P.toScheme).map li z = xi := by
    apply (OpenPresentation.map i.embedding).isOpenEmbedding.injective
    change OpenPresentation.map i.embedding (OpenPresentation.map (l.transition i li.le) z) = _
    rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← OpenPresentation.map_comp, Chart.transition_embedding]
    exact hz
  have hzj : (ordinaryDiagram P.toScheme).map lj z = xj := by
    apply (OpenPresentation.map j.embedding).isOpenEmbedding.injective
    change OpenPresentation.map j.embedding (OpenPresentation.map (l.transition j lj.le) z) = _
    rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← OpenPresentation.map_comp, Chart.transition_embedding]
    exact hz.trans he
  rw [← hzi, ← hzj]
  exact (congrArg (fun f => f z) (colimit.w (ordinaryDiagram P.toScheme) li)).trans
    (congrArg (fun f => f z) (colimit.w (ordinaryDiagram P.toScheme) lj)).symm

/-- The presentation comparison is open because its restrictions to the covering
charts are ordinary open immersions. -/
theorem presentationComparison_isOpenMap (P : OpenPresentation.{u}) :
    IsOpenMap (presentationComparison P) := by
  intro U hU
  have hi : presentationComparison P '' U =
      ⋃ i : Chart P.toScheme, OpenPresentation.map i.embedding '' ((chartι P.toScheme i) ⁻¹' U) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
        (ordinaryDiagram P.toScheme) p
      exact Set.mem_iUnion.mpr ⟨i, r, hp,
        (congrArg (fun f => f r) (chartι_presentationComparison P i)).symm⟩
    · intro hq
      obtain ⟨i, r, hr, hq⟩ := Set.mem_iUnion.mp hq
      exact ⟨chartι P.toScheme i r, hr,
        (congrArg (fun f => f r) (chartι_presentationComparison P i)).trans hq⟩
  rw [hi]
  apply isOpen_iUnion
  intro i
  exact (OpenPresentation.map i.embedding).isOpenEmbedding.isOpenMap _
    (hU.preimage (by fun_prop))

/-- Actual native stalk maps of the comparison are isomorphisms, as checked on
its covering open charts. -/
instance presentationComparison_stalk_isIso (P : OpenPresentation.{u})
    (x : extension P.toScheme) : IsIso ((presentationComparison P).stalkMap x) := by
  obtain ⟨i, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
    (ordinaryDiagram P.toScheme) x
  have h := AlgebraicGeometry.Scheme.Hom.stalkMap_congr_hom _ _
    (chartι_presentationComparison P i) r
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp, ← IsIso.eq_comp_inv] at h
  change IsIso ((presentationComparison P).stalkMap (chartι P.toScheme i r))
  rw [h]
  infer_instance

instance presentationComparison_isOpenImmersion (P : OpenPresentation.{u}) :
    AlgebraicGeometry.IsOpenImmersion (presentationComparison P) :=
  AlgebraicGeometry.IsOpenImmersion.of_isIso_stalkMap _
    (.of_continuous_injective_isOpenMap (by fun_prop)
      (presentationComparison_injective P) (presentationComparison_isOpenMap P))

instance presentationComparison_isIso (P : OpenPresentation.{u}) : IsIso (presentationComparison P) := by
  apply (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_epi_base _).mpr
  refine ⟨inferInstance, ?_⟩
  rw [TopCat.epi_iff_surjective]
  exact presentationComparison_surjective P

/-- Global intrinsic atlas extension recovers the previously constructed
ordinary extension of every affine-open presentation. -/
def presentationIso (P : OpenPresentation.{u}) : extension P.toScheme ≅ P.ordinary :=
  asIso (presentationComparison P)

/-- Empty intrinsic sources map by open immersions; the stalk condition is vacuous. -/
theorem isOpenImmersion_of_isEmpty {X Y : PointedMonoidScheme.Scheme.{u}}
    [IsEmpty X] (f : X ⟶ Y) : SheafedSpace.IsOpenImmersion f.toHom := by
  have (x : X) : IsIso (f.toHom.hom.stalkMap x) := isEmptyElim x
  exact SheafedSpace.IsOpenImmersion.of_stalk_iso f.toHom (Topology.IsOpenEmbedding.of_isEmpty _)

/-- An affine source whose image lies in an open has its whole image in a single
affine chart contained in that open. Empty sources remain allowed. -/
theorem affine_image_in_chart_subset (B : PointedCommMonCat.{u})
    {Y : PointedMonoidScheme.Scheme.{u}} (f : PointedMonoidScheme.Scheme.affine B ⟶ Y)
    (U : Opens Y) (hU : Set.range f.toHom.hom.base ⊆ U) :
    ∃ j : Chart Y, Set.range f.toHom.hom.base ⊆ j.val ∧ j.val ≤ U := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have := hB
    have : IsEmpty (PointedMonoidScheme.Scheme.affine B) := inferInstanceAs (IsEmpty (Prime B))
    have := isOpenImmersion_of_isEmpty f
    exact ⟨⟨PointedMonoidScheme.Scheme.openRange f, B,
      ⟨PointedMonoidScheme.Scheme.isoOpenRange f⟩⟩, le_rfl, hU⟩
  · have := hB
    let p : PointedMonoidScheme.Scheme.affine B := closedPoint (A := B)
    obtain ⟨j, hj, hjU⟩ := exists_chart_subset Y U (f.toHom.hom.base p) (hU ⟨p, rfl⟩)
    have hall : f.toHom.hom.base ⁻¹' (j.val : Set Y) = Set.univ :=
      open_eq_univ_of_closedPoint_mem (j.val.isOpen.preimage f.toHom.hom.base.hom.continuous) hj
    refine ⟨j, ?_, hjU⟩
    rintro _ ⟨q, rfl⟩
    exact Set.eq_univ_iff_forall.mp hall q

/-- The same single-chart factorization applies to the internally chosen full
open presentations of the source affine charts. -/
theorem chart_image_in_chart_subset {X Y : PointedMonoidScheme.Scheme.{u}}
    (i : Chart X) (f : i.presentation.toScheme ⟶ Y)
    (U : Opens Y) (hU : Set.range f.toHom.hom.base ⊆ U) :
    ∃ j : Chart Y, Set.range f.toHom.hom.base ⊆ j.val ∧ j.val ≤ U := by
  let e := (PointedMonoidScheme.Scheme.affine i.monoid).restrictTopIso
  let g := e.inv ≫ f
  have hg : Set.range g.toHom.hom.base ⊆ U := by
    rintro _ ⟨q, rfl⟩
    exact hU ⟨e.inv.toHom.hom.base q, rfl⟩
  obtain ⟨j, hj, hjU⟩ := affine_image_in_chart_subset i.monoid g U hg
  refine ⟨j, ?_, hjU⟩
  rintro _ ⟨q, rfl⟩
  have he := congrArg (fun k => k.toHom.hom.base q) e.hom_inv_id
  change e.inv.toHom.hom.base (e.hom.toHom.hom.base q) = q at he
  have hq := hj ⟨e.hom.toHom.hom.base q, rfl⟩
  change f.toHom.hom.base (e.inv.toHom.hom.base (e.hom.toHom.hom.base q)) ∈ j.val at hq
  exact he ▸ hq

/-- Factor an actual intrinsic map through a target chart whenever its image lies there. -/
def liftToChart {X Y : PointedMonoidScheme.Scheme.{u}}
    (j : Chart Y) (f : X ⟶ Y) (h : Set.range f.toHom.hom.base ⊆ j.val) : X ⟶ j.presentation.toScheme := by
  have hr : Set.range f.toHom.hom.base ⊆ Set.range j.embedding.toHom.hom.base :=
    j.embedding_range.symm ▸ h
  exact ⟨PointedMonoidScheme.liftOpen j.embedding.toHom f.toHom hr,
    PointedMonoidScheme.isLocal_liftOpen _ _ hr f.isLocal⟩

@[simp] theorem liftToChart_embedding {X Y : PointedMonoidScheme.Scheme.{u}}
    (j : Chart Y) (f : X ⟶ Y) (h : Set.range f.toHom.hom.base ⊆ j.val) :
    liftToChart j f h ≫ j.embedding = f :=
  PointedMonoidScheme.Scheme.Hom.ext (PointedMonoidScheme.liftOpen_fac _ _ _)

/-- A target chart embedding detects equality of intrinsic maps. -/
theorem Chart.embedding_cancel {Y S : PointedMonoidScheme.Scheme.{u}} (j : Chart Y)
    (f g : S ⟶ j.presentation.toScheme) (h : f ≫ j.embedding = g ≫ j.embedding) : f = g := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  apply (cancel_mono j.embedding.toHom).mp
  exact congrArg PointedMonoidScheme.Scheme.Hom.toHom h

/-- Different target-chart factorizations induce the same map into the ordinary
global extension, by an actual common smaller affine chart. -/
theorem factor_extension_eq {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) (j k : Chart Y)
    (g : i.presentation.toScheme ⟶ j.presentation.toScheme)
    (h : i.presentation.toScheme ⟶ k.presentation.toScheme)
    (hg : g ≫ j.embedding = f) (hh : h ≫ k.embedding = f) :
    OpenPresentation.map g ≫ chartι Y j = OpenPresentation.map h ≫ chartι Y k := by
  have hU : Set.range f.toHom.hom.base ⊆ (j.val ⊓ k.val : Opens Y) := by
    rintro _ ⟨q, rfl⟩
    constructor
    · have hp := congrArg (fun m => m.toHom.hom.base q) hg
      exact hp ▸ j.embedding_range.le ⟨g.toHom.hom.base q, rfl⟩
    · have hp := congrArg (fun m => m.toHom.hom.base q) hh
      exact hp ▸ k.embedding_range.le ⟨h.toHom.hom.base q, rfl⟩
  obtain ⟨l, hfl, hl⟩ := chart_image_in_chart_subset i f (j.val ⊓ k.val) hU
  let a := liftToChart l f hfl
  let lj : l ⟶ j := homOfLE (hl.trans inf_le_left)
  let lk : l ⟶ k := homOfLE (hl.trans inf_le_right)
  have haj : a ≫ l.transition j lj.le = g := by
    apply j.embedding_cancel
    rw [Category.assoc, Chart.transition_embedding, hg]
    exact liftToChart_embedding l f hfl
  have hak : a ≫ l.transition k lk.le = h := by
    apply k.embedding_cancel
    rw [Category.assoc, Chart.transition_embedding, hh]
    exact liftToChart_embedding l f hfl
  have hj : OpenPresentation.map g ≫ chartι Y j = OpenPresentation.map a ≫ chartι Y l := by
    rw [← haj, OpenPresentation.map_comp, Category.assoc]
    exact congrArg (fun m => OpenPresentation.map a ≫ m) (colimit.w (ordinaryDiagram Y) lj)
  have hk : OpenPresentation.map h ≫ chartι Y k = OpenPresentation.map a ≫ chartι Y l := by
    rw [← hak, OpenPresentation.map_comp, Category.assoc]
    exact congrArg (fun m => OpenPresentation.map a ≫ m) (colimit.w (ordinaryDiagram Y) lk)
  exact hj.trans hk.symm

/-- An internal target-chart choice for a map from an affine chart. -/
def targetChart {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) : Chart Y :=
  Classical.choose (chart_image_in_chart_subset i f ⊤ (Set.subset_univ _))

def targetLift {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) : i.presentation.toScheme ⟶ (targetChart i f).presentation.toScheme :=
  liftToChart (targetChart i f) f (Classical.choose_spec
    (chart_image_in_chart_subset i f ⊤ (Set.subset_univ _))).1

@[simp] theorem targetLift_embedding {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) : targetLift i f ≫ (targetChart i f).embedding = f :=
  liftToChart_embedding _ _ _

/-- Extend a map from an affine chart into an arbitrary intrinsic scheme. -/
def chartMap {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) : i.presentation.ordinary ⟶ extension Y :=
  OpenPresentation.map (targetLift i f) ≫ chartι Y (targetChart i f)

/-- The map is independent of the internal target-chart choice. -/
theorem chartMap_eq {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) (j : Chart Y)
    (g : i.presentation.toScheme ⟶ j.presentation.toScheme) (hg : g ≫ j.embedding = f) :
    chartMap i f = OpenPresentation.map g ≫ chartι Y j :=
  factor_extension_eq i f _ j _ g (targetLift_embedding i f) hg

/-- Local extension commutes with arbitrary intrinsic maps between affine charts. -/
theorem chartMap_precompose {X Y Z : PointedMonoidScheme.Scheme.{u}}
    (i : Chart X) (j : Chart Y) (g : i.presentation.toScheme ⟶ j.presentation.toScheme)
    (f : j.presentation.toScheme ⟶ Z) :
    chartMap i (g ≫ f) = OpenPresentation.map g ≫ chartMap j f := by
  rw [chartMap_eq i (g ≫ f) (targetChart j f) (g ≫ targetLift j f)
    (by rw [Category.assoc, targetLift_embedding])]
  rw [OpenPresentation.map_comp, Category.assoc]
  rfl

/-- The local extensions of a global intrinsic map form a cocone. -/
def mapCocone {X Y : PointedMonoidScheme.Scheme.{u}} (F : X ⟶ Y) : Cocone (ordinaryDiagram X) where
  pt := extension Y
  ι.app i := chartMap i (i.embedding ≫ F)
  ι.naturality {i j} h := by
    change OpenPresentation.map (i.transition j h.le) ≫ chartMap j (j.embedding ≫ F) =
      chartMap i (i.embedding ≫ F) ≫ 𝟙 _
    rw [Category.comp_id, ← chartMap_precompose, ← Category.assoc, Chart.transition_embedding]

/-- Ring extension of every actual intrinsic scheme morphism, by ordinary descent. -/
def map {X Y : PointedMonoidScheme.Scheme.{u}} (F : X ⟶ Y) : extension X ⟶ extension Y :=
  colimit.desc (ordinaryDiagram X) (mapCocone F)

@[simp] theorem chartι_map {X Y : PointedMonoidScheme.Scheme.{u}}
    (F : X ⟶ Y) (i : Chart X) : chartι X i ≫ map F = chartMap i (i.embedding ≫ F) :=
  colimit.ι_desc _ _

/-- The chart equations uniquely determine the extended global morphism. -/
theorem map_unique {X Y : PointedMonoidScheme.Scheme.{u}} (F : X ⟶ Y)
    (g : extension X ⟶ extension Y)
    (hg : ∀ i, chartι X i ≫ g = chartMap i (i.embedding ≫ F)) : g = map F := by
  apply colimit.hom_ext
  intro i
  exact (hg i).trans (chartι_map F i).symm

@[simp] theorem map_id (X : PointedMonoidScheme.Scheme.{u}) : map (𝟙 X) = 𝟙 (extension X) := by
  apply colimit.hom_ext
  intro i
  change chartι X i ≫ map (𝟙 X) = chartι X i ≫ 𝟙 _
  rw [chartι_map, Category.comp_id, Category.comp_id,
    chartMap_eq i i.embedding i (𝟙 _) (Category.id_comp _), OpenPresentation.map_id,
    Category.id_comp]

@[simp] theorem map_comp {X Y Z : PointedMonoidScheme.Scheme.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    map (F ≫ G) = map F ≫ map G := by
  apply colimit.hom_ext
  intro i
  change chartι X i ≫ map (F ≫ G) = chartι X i ≫ map F ≫ map G
  rw [chartι_map]
  change chartMap i (i.embedding ≫ F ≫ G) = chartι X i ≫ map F ≫ map G
  rw [← Category.assoc (chartι X i) (map F) (map G), chartι_map]
  let j := targetChart i (i.embedding ≫ F)
  let g := targetLift i (i.embedding ≫ F)
  rw [chartMap_eq i (i.embedding ≫ F) j g (targetLift_embedding i _),
    Category.assoc, chartι_map, ← chartMap_precompose]
  rw [← Category.assoc g j.embedding G,
    show g ≫ j.embedding = i.embedding ≫ F from targetLift_embedding i _, Category.assoc]

/-- Geometric ring extension on the intrinsic scheme category.
Its morphisms and functor laws are derived from chart descent. -/
def extensionFunctor : PointedMonoidScheme.Scheme.{u} ⥤ AlgebraicGeometry.Scheme.{u} where
  obj := extension
  map := map
  map_id := map_id
  map_comp := map_comp

/-- A local map into a presented scheme recovers its direct affine-open extension. -/
theorem chartMap_presentationComparison {X : PointedMonoidScheme.Scheme.{u}}
    (i : Chart X) (P : OpenPresentation.{u}) (f : i.presentation.toScheme ⟶ P.toScheme) :
    chartMap i f ≫ presentationComparison P = OpenPresentation.map f := by
  rw [chartMap, Category.assoc, chartι_presentationComparison,
    ← OpenPresentation.map_comp, targetLift_embedding]

/-- Recovery of affine-open extension is natural for every intrinsic morphism. -/
theorem presentationComparison_natural {P Q : OpenPresentation.{u}} (f : P.toScheme ⟶ Q.toScheme) :
    map f ≫ presentationComparison Q = presentationComparison P ≫ OpenPresentation.map f := by
  apply colimit.hom_ext
  intro i
  change chartι P.toScheme i ≫ map f ≫ presentationComparison Q =
    chartι P.toScheme i ≫ presentationComparison P ≫ OpenPresentation.map f
  rw [← Category.assoc (chartι P.toScheme i) (map f), chartι_map,
    chartMap_presentationComparison,
    ← Category.assoc (chartι P.toScheme i) (presentationComparison P),
    chartι_presentationComparison, ← OpenPresentation.map_comp]

/-- The global construction and the auxiliary affine-open construction agree
by a natural isomorphism, with no comparison supplied as input. -/
def presentationNatIso :
    (inducedFunctor OpenPresentation.toScheme) ⋙ extensionFunctor ≅ affineOpenFunctor :=
  NatIso.ofComponents presentationIso (fun f => presentationComparison_natural f.hom)

end PointedMonoidAtlasExtension

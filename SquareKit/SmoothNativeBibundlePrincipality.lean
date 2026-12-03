import SquareKit.SmoothNativeBibundleRecovery
import SquareKit.SheafGroupoidBibundleOpposite
import SquareKit.SmoothManifoldIsoReconstruction

/-! Smooth-cover reflection through the represented opposite bibundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.ManifoldRealization
open CategoryTheory Opposite
open scoped Manifold ContDiff
abbrev realStage := op (op (SmoothPresentationSite.free 0))
variable (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold (modelWithCorners d) ∞ M]

def realSectionEquiv : (object d M).obj.obj realStage ≃ M :=
  (ChartFamily.preferred (n := d) (M := M)).charts.realEquiv
    (ChartFamily.preferred (n := d) (M := M)).atlas.covers

abbrev pointSection := (realSectionEquiv d M).symm

variable {d M} {c : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (Space c) N]
  [IsManifold (modelWithCorners c) ∞ N]
theorem map_pointSection (f : M → N) (hf : ContMDiff (modelWithCorners d) (modelWithCorners c) ∞ f) (x : M) :
    (map f hf).hom.app realStage (pointSection d M x) = pointSection c N (f x) := by
  apply (realSectionEquiv c N).injective
  rw [Equiv.apply_symm_apply]
  exact congrFun (reconstruct_map f hf) x
end SquareKit.ManifoldRealization

namespace SquareKit.SmoothNativeBibundle.Principality
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}
  (P : Bibundle (E := E) G SG H SH)
  (hP : SheafGroupoid.Bibundle.LeftPrincipal (Realization.toBibundle G SG P))

abbrev oppositeRight := SheafGroupoid.Bibundle.oppositeRight (Realization.toBibundle G SG P) hP
abbrev OppositeTotal := SmoothNativePrincipalBundle.Recovery.Total G SG (oppositeRight G SG P hP)
abbrev oppositeNative := SmoothNativePrincipalBundle.Recovery.principal G SG (oppositeRight G SG P hP)
abbrev oppositeIso := SmoothNativePrincipalBundle.Recovery.totalIso G SG (oppositeRight G SG P hP)
abbrev displayIso := SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display
  (SmoothNativeGroupoid.Realization.operations H SH) (Realization.projection G SG P) (Realization.anchor G SG P))

/-- The opposite's derived total realizes the same total sheaf, across the actual dimensions. -/
def totalIso : object n (OppositeTotal G SG P hP) ≅ object m E :=
  oppositeIso G SG P hP ≪≫ SheafGroupoid.Bibundle.oppositeTotalIso (Realization.toBibundle G SG P) ≪≫ displayIso G SG P

def totalDiffeomorph : Diffeomorph (modelWithCorners n) (modelWithCorners m) (OppositeTotal G SG P hP) E ∞ :=
  reconstructIso (totalIso G SG P hP)

theorem opposite_projection : (oppositeIso G SG P hP).hom ≫ SheafGroupoid.Bundle.projection (oppositeRight G SG P hP) =
    map (oppositeNative G SG P hP).projection (oppositeNative G SG P hP).projection_smooth :=
  congrArg (fun f : object n (OppositeTotal G SG P hP) ⟶ SheafRelation.product (object n O) (object m B) => f ≫ SheafRelation.fst _ _)
    (SmoothNativePrincipalBundle.Recovery.totalIso_display G SG (oppositeRight G SG P hP))

theorem swap_anchor : (SheafGroupoid.Bibundle.oppositeTotalIso (Realization.toBibundle G SG P)).hom ≫
    (displayIso G SG P).hom ≫ map P.right.anchor P.right.anchor_smooth =
      SheafGroupoid.Bundle.projection (oppositeRight G SG P hP) := by
  ext U z
  exact congrArg Prod.snd z.2.property

theorem totalIso_anchor : (totalIso G SG P hP).hom ≫ map P.right.anchor P.right.anchor_smooth =
    map (oppositeNative G SG P hP).projection (oppositeNative G SG P hP).projection_smooth := by
  change (((oppositeIso G SG P hP).hom ≫
    (SheafGroupoid.Bibundle.oppositeTotalIso (Realization.toBibundle G SG P)).hom) ≫ (displayIso G SG P).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, swap_anchor G SG P hP, opposite_projection G SG P hP]

theorem totalDiffeomorph_anchor (x : OppositeTotal G SG P hP) :
    P.right.anchor (totalDiffeomorph G SG P hP x) = (oppositeNative G SG P hP).projection x := by
  have hm : map (P.right.anchor ∘ totalDiffeomorph G SG P hP)
      (P.right.anchor_smooth.comp (totalDiffeomorph G SG P hP).contMDiff_toFun) =
      map (oppositeNative G SG P hP).projection (oppositeNative G SG P hP).projection_smooth := by
    rw [map_comp (totalDiffeomorph G SG P hP) P.right.anchor
      (totalDiffeomorph G SG P hP).contMDiff_toFun P.right.anchor_smooth]
    change map (reconstruct (totalIso G SG P hP).hom) (reconstruct_smooth (totalIso G SG P hP).hom) ≫ _ = _
    rw [map_reconstruct, totalIso_anchor]
  exact congrFun (map_injective _ _ hm) x

theorem anchor_equation : P.right.anchor =
    (oppositeNative G SG P hP).projection ∘ (totalDiffeomorph G SG P hP).symm := by
  funext e
  simpa only [Function.comp_apply, Diffeomorph.apply_symm_apply] using
    totalDiffeomorph_anchor G SG P hP ((totalDiffeomorph G SG P hP).symm e)

include hP in
/-- Sheaf principality reflects the smooth-cover condition, not merely anchor surjectivity. -/
theorem anchor_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners n) ∞ P.right.anchor := by
  rw [anchor_equation G SG P hP]
  intro e
  exact ((totalDiffeomorph G SG P hP).symm.isLocalDiffeomorph e).comp (modelWithCorners n) O
    ((oppositeNative G SG P hP).projection_etale _)

include hP in
theorem anchor_surjective : Function.Surjective P.right.anchor := by
  intro y
  obtain ⟨x,hx⟩ := (oppositeNative G SG P hP).projection_surjective y
  exact ⟨totalDiffeomorph G SG P hP x,(totalDiffeomorph_anchor G SG P hP x).trans hx⟩

abbrev leftGroupoid := SmoothNativeGroupoid.Realization.operations G SG
abbrev rightGroupoid := SmoothNativeGroupoid.Realization.operations H SH

def pointFiber (e : E) (k : O) (ha : P.right.anchor e = k) :
    SheafGroupoid.Bundle.Fiber (rightGroupoid (H := H) (SH := SH)) (leftGroupoid G SG).objects
      (Realization.toBibundle G SG P).right.family
      (SheafGroupoid.Bundle.atSection (H := leftGroupoid G SG) ⟨pointSection m B (P.right.projection e)⟩)
      ⟨pointSection n O k⟩ :=
  ⟨pointSection m E e, Prod.ext (map_pointSection P.right.projection P.right.projection_smooth e)
    ((map_pointSection P.right.anchor P.right.anchor_smooth e).trans (congrArg (pointSection n O) ha))⟩

theorem leftAct_point {x y : (leftGroupoid G SG).Section realStage} (g : x ⟶ y)
    (k : (rightGroupoid (H := H) (SH := SH)).Section realStage)
    (z : SheafGroupoid.Bundle.Fiber (rightGroupoid (H := H) (SH := SH)) (leftGroupoid G SG).objects
      (Realization.toBibundle G SG P).right.family (SheafGroupoid.Bundle.atSection x) k)
    (q : P.LeftDomain) (hz : z.val = pointSection m E q.val.1)
    (hg : SheafGroupoid.sectionEquiv g.map = pointSection m C q.val.2) :
    ((Realization.toBibundle G SG P).left.act g k z).val = pointSection m E (P.left.act q) := by
  let e := SheafGroupoid.Bundle.FromTotal.fiberEquiv (rightGroupoid (H := H) (SH := SH))
    (Realization.projection G SG P) (Realization.anchor G SG P) (SheafGroupoid.Bundle.atSection x) k z
  have hi : SheafGroupoid.sectionEquiv
      (Realization.actionPair G SG P e.val g.map (e.property.1.trans g.source.symm)) =
      pointSection m P.LeftDomain q := by
    apply Types.ext_of_isPullback (SheafImage.sections_isPullback (Realization.square G SG P) realStage)
    · rw [← SheafGroupoid.sectionEquiv_comp, Realization.actionPair_first]
      change SheafGroupoid.sectionEquiv (SheafGroupoid.sectionEquiv.symm z.val) = _
      rw [Equiv.apply_symm_apply]
      exact hz.trans (map_pointSection (fun t : P.LeftDomain => t.val.1)
        (SmoothEtalePullback.sheets P.right.projection_smooth SG.source_etale).smooth_proj q).symm
    · rw [← SheafGroupoid.sectionEquiv_comp, Realization.actionPair_second]
      exact hg.trans (map_pointSection (fun t : P.LeftDomain => t.val.2)
        (SmoothEtalePullback.model_second_smooth P.right.projection_smooth SG.source_etale) q).symm
  change SheafGroupoid.sectionEquiv
    (Realization.actionPair G SG P e.val g.map (e.property.1.trans g.source.symm) ≫ map P.left.act P.left.smooth) = _
  rw [SheafGroupoid.sectionEquiv_comp, hi]
  exact map_pointSection P.left.act P.left.smooth q

def pointArrow (g : C) {x y : B} (hs : G.source g = x) (ht : G.target g = y) :
    (leftGroupoid G SG).SectionArrow ⟨pointSection m B x⟩ ⟨pointSection m B y⟩ :=
  ((leftGroupoid G SG).sectionArrowEquiv _ _).symm ⟨pointSection m C g,
    (map_pointSection G.source SG.source_etale.contMDiff g).trans (congrArg (pointSection m B) hs),
    (map_pointSection G.target SG.target_etale.contMDiff g).trans (congrArg (pointSection m B) ht)⟩

theorem pointArrow_value (g : C) {x y : B} (hs : G.source g = x) (ht : G.target g = y) :
    SheafGroupoid.sectionEquiv (pointArrow G SG g hs ht).map = pointSection m C g :=
  Equiv.apply_symm_apply _ _

include hP in
theorem unique_left_arrows : SmoothNativePrincipalBundle.Pairing.UniqueArrows (p := P.right.anchor)
    P.right.projection_smooth SG.source_etale P.left.act := by
  intro x y hxy
  obtain ⟨g,hg,hu⟩ := hP.principal ⟨pointSection m B (P.right.projection y)⟩
    ⟨pointSection m B (P.right.projection x)⟩ ⟨pointSection n O (P.right.anchor y)⟩
    (pointFiber G SG P y (P.right.anchor y) rfl) (pointFiber G SG P x (P.right.anchor y) hxy)
  let a := realSectionEquiv m C (SheafGroupoid.sectionEquiv g.map)
  have ha : pointSection m C a = SheafGroupoid.sectionEquiv g.map := Equiv.symm_apply_apply _ _
  have hs : P.right.projection y = G.source a := by
    apply (pointSection m B).injective
    have hsource := ((leftGroupoid G SG).sectionArrowEquiv _ _ g).property.1
    exact hsource.symm.trans ((congrArg ((map G.source SG.source_etale.contMDiff).hom.app realStage) ha.symm).trans
      (map_pointSection G.source SG.source_etale.contMDiff a))
  refine ⟨⟨a,hs⟩, ?_, ?_⟩
  · apply (pointSection m E).injective
    exact (leftAct_point G SG P g _ (pointFiber G SG P y (P.right.anchor y) rfl)
      ⟨(y,a),hs⟩ rfl ha.symm).symm.trans (congrArg Subtype.val hg)
  · intro b hb
    have ht : G.target b.val = P.right.projection x :=
      (P.left.projection ⟨(y,b.val),b.property⟩).symm.trans (congrArg P.right.projection hb)
    let f := pointArrow G SG b.val b.property.symm ht
    have hf : (Realization.toBibundle G SG P).left.act f ⟨pointSection n O (P.right.anchor y)⟩
        (pointFiber G SG P y (P.right.anchor y) rfl) = pointFiber G SG P x (P.right.anchor y) hxy := by
      apply Subtype.ext
      exact (leftAct_point G SG P f _ (pointFiber G SG P y (P.right.anchor y) rfl)
        ⟨(y,b.val),b.property⟩ rfl (pointArrow_value G SG b.val b.property.symm ht)).trans
          (congrArg (pointSection m E) hb)
    apply Subtype.ext
    apply (pointSection m C).injective
    exact (pointArrow_value G SG b.val b.property.symm ht).symm.trans
      ((congrArg (fun f => SheafGroupoid.sectionEquiv f.map) (hu f hf)).trans ha.symm)

include hP in
theorem leftPrincipal : P.LeftPrincipal where
  anchor_etale := anchor_etale G SG P hP
  anchor_surjective := anchor_surjective G SG P hP
  unique_arrows := unique_left_arrows G SG P hP

section Forward
variable (hp : P.LeftPrincipal)
open Realization SmoothEtalePullback

include hp in
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ A] in
/-- The derived left pairing realizes the action square at every parameter sheaf. -/
theorem leftAction_isPullback : IsPullback (act G SG P) (first G SG P) (anchor G SG P) (anchor G SG P) := by
  refine (model_isPullback hp.anchor_etale.contMDiff hp.anchor_etale).of_iso'
    (diffeomorphIso (P.leftPairing hp)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change map (P.leftPairing hp) (P.leftPairing hp).contMDiff_toFun ≫ map _ _ = act G SG P
    rw [← map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    change map (P.leftPairing hp) (P.leftPairing hp).contMDiff_toFun ≫ map _ _ = first G SG P
    rw [← map_comp]
    rfl
  · simp
  · simp

include hp in
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ A] in
theorem anchor_isLocallySurjective : Presheaf.IsLocallySurjective SmoothOpenSite.topology (anchor G SG P).hom :=
  SmoothEtaleMaps.map_isLocallySurjective P.right.anchor hp.anchor_etale hp.anchor_surjective

include hp in
theorem unique_left_transport {T : Sheaf SmoothOpenSite.topology Type}
    {x y : (leftGroupoid G SG).Object T} (e f : T ⟶ object m E)
    (he : e ≫ projection G SG P = x.map) (hf : f ≫ projection G SG P = y.map)
    (ha : e ≫ anchor G SG P = f ≫ anchor G SG P) :
    ∃! g : (leftGroupoid G SG).Arrow x y, (totalLeftAction G SG P).act e g he = f := by
  let d := (leftAction_isPullback G SG P hp).lift f e ha.symm
  have hda : d ≫ act G SG P = f := (leftAction_isPullback G SG P hp).lift_fst _ _ _
  have hdf : d ≫ first G SG P = e := (leftAction_isPullback G SG P hp).lift_snd _ _ _
  let g : (leftGroupoid G SG).Arrow x y := {
    map := d ≫ second G SG P
    source := by
      change (d ≫ second G SG P) ≫ SmoothNativeGroupoid.Realization.source G SG = x.map
      rw [Category.assoc, ← (square G SG P).w, ← Category.assoc, hdf]
      exact he
    target := by
      change (d ≫ second G SG P) ≫ SmoothNativeGroupoid.Realization.target G SG = y.map
      rw [Category.assoc, ← act_projection, ← Category.assoc, hda]
      exact hf }
  have hd : actionPair G SG P e g.map (he.trans g.source.symm) = d := by
    apply (square G SG P).hom_ext
    · exact (actionPair_first _ _ _ _ _ _).trans hdf.symm
    · exact actionPair_second _ _ _ _ _ _
  refine ⟨g, ?_, ?_⟩
  · change actionPair G SG P e g.map (he.trans g.source.symm) ≫ act G SG P = f
    rw [hd, hda]
  · intro h hh
    have hd' : actionPair G SG P e h.map (he.trans h.source.symm) = d := by
      apply (leftAction_isPullback G SG P hp).hom_ext
      · exact hh.trans hda.symm
      · exact (actionPair_first _ _ _ _ _ _).trans hdf.symm
    apply SheafGroupoid.Operations.Arrow.ext
    exact (actionPair_second G SG P e h.map (he.trans h.source.symm)).symm.trans
      (congrArg (fun z => z ≫ second G SG P) hd')

theorem realized_anchor : SheafGroupoid.Bundle.BalancedProduct.anchor (toBibundle G SG P).right =
    (displayIso G SG P).hom ≫ anchor G SG P := by
  change SplitSheaf.p (SheafGroupoid.Bundle.FromTotal.family (rightGroupoid (H := H) (SH := SH))
    (projection G SG P) (anchor G SG P)) ≫ SheafRelation.snd _ _ = _
  rw [← SplitSheaf.displayIso_projection, Category.assoc]
  rfl

include hp in
/-- Smooth-cover-qualified native left principality gives all-stage sheaf left principality. -/
theorem realized_leftPrincipal : SheafGroupoid.Bibundle.LeftPrincipal (toBibundle G SG P) where
  principal x y k z w := by
    let e := SheafGroupoid.Bundle.FromTotal.fiberEquiv (rightGroupoid (H := H) (SH := SH))
      (projection G SG P) (anchor G SG P) (SheafGroupoid.Bundle.atSection x) k z
    let f := SheafGroupoid.Bundle.FromTotal.fiberEquiv (rightGroupoid (H := H) (SH := SH))
      (projection G SG P) (anchor G SG P) (SheafGroupoid.Bundle.atSection y) k w
    obtain ⟨g,hg,hu⟩ := unique_left_transport G SG P hp e.val f.val e.property.1 f.property.1
      (e.property.2.trans f.property.2.symm)
    refine ⟨g, ?_, ?_⟩
    · apply (SheafGroupoid.Bundle.FromTotal.fiberEquiv (rightGroupoid (H := H) (SH := SH))
        (projection G SG P) (anchor G SG P) (SheafGroupoid.Bundle.atSection y) k).injective
      apply Subtype.ext
      exact ((totalLeftAction G SG P).fiberAct_value g k z).trans hg
    · intro h hh
      apply hu h
      exact ((totalLeftAction G SG P).fiberAct_value h k z).symm.trans
        (congrArg (fun t => (SheafGroupoid.Bundle.FromTotal.fiberEquiv (rightGroupoid (H := H) (SH := SH))
          (projection G SG P) (anchor G SG P) (SheafGroupoid.Bundle.atSection y) k t).val) hh)
  locallySurjective := by
    have : Presheaf.IsLocallySurjective SmoothOpenSite.topology (anchor G SG P).hom :=
      anchor_isLocallySurjective G SG P hp
    rw [realized_anchor]
    infer_instance
end Forward

theorem leftPrincipal_iff : P.LeftPrincipal ↔
    SheafGroupoid.Bibundle.LeftPrincipal (Realization.toBibundle G SG P) :=
  ⟨realized_leftPrincipal G SG P, leftPrincipal G SG P⟩

end SquareKit.SmoothNativeBibundle.Principality

import SquareKit.SmoothNativeAnafunctorComparison
import SquareKit.SheafGroupoidBibundleRefinementCoherence

/-! Compatibility of the chosen cover comparisons with actual anafunctor maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor.Comparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (S : Span (m := m) (n := n) G SG H)


section Refinement
variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
  [IsManifold (modelWithCorners d) ∞ Y]
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
  (r : Y → S.Carrier) (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
  (comm : ∀ y, S.cover (r y) = q y)

/-- A native smooth cover refinement gives the actual natural tensor-pullback comparison. -/
def nativeRefinementPullbackNatIso :
    SheafGroupoid.Bibundle.TensorMaps.tensorLeftFunctor (K := Realization.operations H SH)
      (refinedCoverBibundle G SG q hq) ≅
    SheafGroupoid.Bibundle.TensorMaps.tensorLeftFunctor (coverBibundle G SG H S) ⋙
      SheafGroupoid.Bibundle.TensorMaps.tensorLeftFunctor (refinementBibundle G SG H S q hq r hr comm) :=
  SheafGroupoid.Bibundle.pullbackRefinementNatIso (refinementBibundle G SG H S q hq r hr comm)
    (coverBibundle G SG H S) (refinedCoverBibundle G SG q hq)
    (refinementCoverComparison G SG H S q hq r hr comm)

/-- The original refined cancellation uses this precise comparison on the actual span bibundle. -/
theorem refinedCoverCancellation_factor :
    refinedCoverCancellation G SG H SH S q hq r hr comm =
    (nativeRefinementPullbackNatIso G SG H SH S q hq r hr comm).app (sheafBibundle G SG H SH S) ≪≫
      SheafGroupoid.Bibundle.tensorIso (Iso.refl (refinementBibundle G SG H S q hq r hr comm))
        (coverCancellation G SG H SH S) ≪≫
      refinementForwardComparison G SG H SH S q hq r hr comm := by
  apply Iso.ext
  rfl

end Refinement

variable (T : Span (m := m) (n := n) G SG H)

/-- Recovering a supplied common-cover map commutes with every further bibundle pullback. -/
theorem mapIso_pullback_refinement
    {L : SheafGroupoid.Operations SmoothOpenSite.topology} [L.Laws]
    (R : SheafGroupoid.Bibundle L
      (Realization.operations (Pullback.operations G SG (S.commonCover G SG H T)
        (S.commonCover_etale G SG H T))
        (Pullback.geometry G SG (S.commonCover G SG H T) (S.commonCover_etale G SG H T))))
    (E : SheafGroupoid.Bibundle L (Realization.operations G SG))
    (j : SheafGroupoid.Bibundle.tensor R (commonCoverBibundle G SG H S T) ≅ E)
    (α : Transformation G SG H S T) :
    SheafGroupoid.Bibundle.map (𝟙 E) (mapIso G SG H SH S T α).hom =
    (SheafGroupoid.Bibundle.pullbackRefinementNatIso R (commonCoverBibundle G SG H S T) E j).hom.app
      (sheafBibundle G SG H SH S) ≫
      SheafGroupoid.Bibundle.map (𝟙 R) (commonMapIso G SG H SH S T α).hom ≫
      (SheafGroupoid.Bibundle.pullbackRefinementNatIso R (commonCoverBibundle G SG H S T) E j).inv.app
        (sheafBibundle G SG H SH T) := by
  rw [SheafGroupoid.Bibundle.pullbackRefinement_map R (commonCoverBibundle G SG H S T) E j
    (mapIso G SG H SH S T α).hom]
  rw [mapIso_pullback G SG H SH S T α]

end SquareKit.SmoothNativeAnafunctor.Comparison

namespace SquareKit.SmoothNativeGroupoid.NaturalTransformation
open CategoryTheory ManifoldRealization
open scoped Manifold ContDiff CategoryTheory.Pseudofunctor.StrongTrans
variable {m n d : ℕ} {B C O A V W : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace V] [ChartedSpace (Space d) V] [IsManifold (modelWithCorners d) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space d) W] [IsManifold (modelWithCorners d) ∞ W]
  {G : Operations B C} [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] (SH : H.Geometry (n := n))
  {K : Operations V W} [K.Laws] (SK : K.Geometry (n := d))
  (e : Functor (m := d) (n := m) K G)
  {f g : Functor (m := m) (n := n) G H} (α : NaturalTransformation f g)

private theorem arrow_transport {L : SheafGroupoid.Operations SmoothOpenSite.topology} [L.Laws]
    {Y : Sheaf SmoothOpenSite.topology Type} {x x' y y' : L.Object Y}
    (hx : x = x') (hy : y = y') (a : x ⟶ y) (b : x' ⟶ y') (h : a.map = b.map) :
    a ≫ eqToHom hy = eqToHom hx ≫ b := by
  cases hx
  cases hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply SheafGroupoid.Operations.Arrow.ext
  exact h

/-- Realization of a supplied transformation commutes with precomposition and the chosen compositor. -/
theorem realizedModification_whiskerLeft :
    Bicategory.whiskerLeft (Functor.realizedTransformation SK SG e) (realizedModification SH SG α) ≫
      (Functor.realizedTransformationComp SK SG e SH g).hom =
    (Functor.realizedTransformationComp SK SG e SH f).hom ≫
      realizedModification SH SK (whiskerLeft e α) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  change (realizedNatTrans SH SG α Y.as.unop).app ((Functor.realizedFunctor SK SG e Y.as.unop).obj x) ≫
      (eqToHom (congrArg CategoryTheory.Functor.toCatHom
        (Functor.realizedFunctor_comp SK SG e SH g Y.as.unop))).toNatTrans.app x =
    (eqToHom (congrArg CategoryTheory.Functor.toCatHom
      (Functor.realizedFunctor_comp SK SG e SH f Y.as.unop))).toNatTrans.app x ≫
      (realizedNatTrans SH SK (whiskerLeft e α) Y.as.unop).app x
  simp only [Cat.eqToHom_app]
  apply arrow_transport
  change (x.map ≫ ManifoldRealization.map e.obj e.obj_smooth) ≫
      ManifoldRealization.map α.app α.smooth =
    x.map ≫ ManifoldRealization.map (α.app ∘ e.obj) _
  rw [ManifoldRealization.map_comp e.obj α.app e.obj_smooth α.smooth, Category.assoc]

/-- The same precomposition equation retains the actual invertible modifications. -/
theorem realizedModificationIso_whiskerLeft :
    Bicategory.whiskerLeftIso (Functor.realizedTransformation SK SG e) (realizedModificationIso SH SG α) ≪≫
      Functor.realizedTransformationComp SK SG e SH g =
    Functor.realizedTransformationComp SK SG e SH f ≪≫
      realizedModificationIso SH SK (whiskerLeft e α) := by
  apply Iso.ext
  exact realizedModification_whiskerLeft SG SH SK e α

/-- Native transformation refinement agrees with both chosen functor-bibundle comparators. -/
theorem realizedBibundle_whiskerLeft :
    SheafGroupoid.Bibundle.tensorIso
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation SK SG e)))
      (SheafGroupoid.Bibundle.functorBibundleModification (realizedModificationIso SH SG α)) ≪≫
      SheafGroupoid.Bibundle.functorBibundleComp (Functor.realizedTransformation SK SG e)
        (Functor.realizedTransformation SG SH g) ≪≫
      SheafGroupoid.Bibundle.functorBibundleModification (Functor.realizedTransformationComp SK SG e SH g) =
    SheafGroupoid.Bibundle.functorBibundleComp (Functor.realizedTransformation SK SG e)
      (Functor.realizedTransformation SG SH f) ≪≫
      SheafGroupoid.Bibundle.functorBibundleModification (Functor.realizedTransformationComp SK SG e SH f) ≪≫
      SheafGroupoid.Bibundle.functorBibundleModification (realizedModificationIso SH SK (whiskerLeft e α)) := by
  rw [← Iso.trans_assoc, SheafGroupoid.Bibundle.functorBibundleModification_precomp, Iso.trans_assoc,
    ← SheafGroupoid.Bibundle.functorBibundleModification_trans,
    ← SheafGroupoid.Bibundle.functorBibundleModification_trans,
    realizedModificationIso_whiskerLeft]

/-- Actual native transformation composition is retained by the chosen functor-bibundle map. -/
theorem realizedBibundleModification_comp {h : Functor (m := m) (n := n) G H}
    (β : NaturalTransformation g h) :
    SheafGroupoid.Bibundle.functorBibundleModification (realizedModificationIso SH SG (comp SH α β)) =
      SheafGroupoid.Bibundle.functorBibundleModification (realizedModificationIso SH SG α) ≪≫
        SheafGroupoid.Bibundle.functorBibundleModification (realizedModificationIso SH SG β) := by
  have hi : realizedModificationIso SH SG (comp SH α β) =
      realizedModificationIso SH SG α ≪≫ realizedModificationIso SH SG β := by
    apply Iso.ext
    exact realizedModification_comp SH SG α β
  rw [hi, SheafGroupoid.Bibundle.functorBibundleModification_trans]

end SquareKit.SmoothNativeGroupoid.NaturalTransformation



namespace SquareKit.SmoothNativeGroupoid.Functor
open CategoryTheory ManifoldRealization
open scoped Manifold ContDiff CategoryTheory.Pseudofunctor.StrongTrans
variable {m n d : ℕ} {B C O A V W : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace V] [ChartedSpace (Space d) V] [IsManifold (modelWithCorners d) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space d) W] [IsManifold (modelWithCorners d) ∞ W]
  {G : Operations B C} [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] (SH : H.Geometry (n := n))
  {K : Operations V W} [K.Laws] (SK : K.Geometry (n := d))

variable {l : ℕ} {U Z : Type}
  [TopologicalSpace U] [ChartedSpace (Space l) U] [IsManifold (modelWithCorners l) ∞ U]
  [TopologicalSpace Z] [ChartedSpace (Space l) Z] [IsManifold (modelWithCorners l) ∞ Z]
  {L : Operations U Z} [L.Laws] (SL : L.Geometry (n := l))

/-- The chosen realization compositor preserves associativity on all stages and dimensions. -/
theorem realizedTransformationComp_assoc
    (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := d) H K)
    (h : Functor (m := d) (n := l) K L) :
    Bicategory.whiskerRight (realizedTransformationComp SG SH f SK g).hom (realizedTransformation SK SL h) ≫
      (realizedTransformationComp SG SK (f.comp g) SL h).hom =
    (Bicategory.associator (realizedTransformation SG SH f) (realizedTransformation SH SK g)
      (realizedTransformation SK SL h)).hom ≫
      Bicategory.whiskerLeft (realizedTransformation SG SH f) (realizedTransformationComp SH SK g SL h).hom ≫
      (realizedTransformationComp SG SH f SL (g.comp h)).hom := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  simp [realizedTransformationComp, realizedTransformation]

/-- The native functor compositor uses the two existing chosen comparisons. -/
def realizedBibundleComp (f : Functor (m := m) (n := n) G H)
    (g : Functor (m := n) (n := d) H K) :
    SheafGroupoid.Bibundle.tensor
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g)) ≅
    SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SK (f.comp g)) :=
  SheafGroupoid.Bibundle.functorBibundleComp (realizedTransformation SG SH f) (realizedTransformation SH SK g) ≪≫
    SheafGroupoid.Bibundle.functorBibundleModification (realizedTransformationComp SG SH f SK g)

/-- Native functor-bibundle composition is associative with the actual bibundle associator. -/
theorem realizedBibundleComp_assoc
    (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := d) H K)
    (h : Functor (m := d) (n := l) K L) :
    SheafGroupoid.Bibundle.map (realizedBibundleComp SG SH SK f g).hom
        (𝟙 (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h))) ≫
      (realizedBibundleComp SG SK SL (f.comp g) h).hom =
    (SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h))).hom ≫
      SheafGroupoid.Bibundle.map (𝟙 (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f)))
        (realizedBibundleComp SH SK SL g h).hom ≫
      (realizedBibundleComp SG SH SL f (g.comp h)).hom := by
  exact SheafGroupoid.Bibundle.functorBibundle_compositor_assoc
    (realizedTransformationComp SG SH f SK g) (realizedTransformationComp SH SK g SL h)
    (realizedTransformationComp SG SK (f.comp g) SL h) (realizedTransformationComp SG SH f SL (g.comp h))
    (realizedTransformationComp_assoc SG SH SK SL f g h)

/-- The chosen native compositors satisfy associativity as isomorphisms. -/
theorem realizedBibundleComp_assoc_iso
    (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := d) H K)
    (h : Functor (m := d) (n := l) K L) :
    SheafGroupoid.Bibundle.tensorIso (realizedBibundleComp SG SH SK f g)
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h))) ≪≫
      realizedBibundleComp SG SK SL (f.comp g) h =
    SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h)) ≪≫
      SheafGroupoid.Bibundle.tensorIso
        (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f)))
        (realizedBibundleComp SH SK SL g h) ≪≫
      realizedBibundleComp SG SH SL f (g.comp h) := by
  apply Iso.ext
  exact realizedBibundleComp_assoc SG SH SK SL f g h

/-- A proved native composition equation transports the full associativity comparison. -/
theorem realizedBibundleComp_assoc_transport
    (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := d) H K)
    (h : Functor (m := d) (n := l) K L) {fg : Functor (m := m) (n := d) G K}
    (e : f.comp g = fg) :
    SheafGroupoid.Bibundle.tensorIso
      (realizedBibundleComp SG SH SK f g ≪≫ eqToIso (congrArg
        (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SK t)) e))
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h))) ≪≫
      realizedBibundleComp SG SK SL fg h =
    SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h)) ≪≫
      SheafGroupoid.Bibundle.tensorIso
        (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f)))
        (realizedBibundleComp SH SK SL g h) ≪≫
      realizedBibundleComp SG SH SL f (g.comp h) ≪≫
      eqToIso (congrArg (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SL t))
        (congrArg (fun t => t.comp h) e)) := by
  subst e
  simpa only [eqToIso_refl, Iso.trans_refl] using realizedBibundleComp_assoc_iso SG SH SK SL f g h

/-- Four proved native composition equations retain the complete associativity square. -/
theorem realizedBibundleComp_assoc_equations
    (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := d) H K)
    (h : Functor (m := d) (n := l) K L)
    {fg : Functor (m := m) (n := d) G K} {gh : Functor (m := n) (n := l) H L}
    {v : Functor (m := m) (n := l) G L}
    (efg : f.comp g = fg) (egh : g.comp h = gh) (el : fg.comp h = v) (er : f.comp gh = v) :
    SheafGroupoid.Bibundle.tensorIso
      (realizedBibundleComp SG SH SK f g ≪≫ eqToIso (congrArg
        (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SK t)) efg))
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h))) ≪≫
      (realizedBibundleComp SG SK SL fg h ≪≫ eqToIso (congrArg
        (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SL t)) el)) =
    SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SK SL h)) ≪≫
      SheafGroupoid.Bibundle.tensorIso
        (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f)))
        (realizedBibundleComp SH SK SL g h ≪≫ eqToIso (congrArg
          (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SL t)) egh)) ≪≫
      (realizedBibundleComp SG SH SL f gh ≪≫ eqToIso (congrArg
        (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SL t)) er)) := by
  subst efg
  subst egh
  subst el
  simpa only [eqToIso_refl, Iso.trans_refl] using realizedBibundleComp_assoc_iso SG SH SK SL f g h

/-- Equality of native functors transports the first factor through the chosen compositor. -/
theorem realizedBibundleComp_congr_left
    {f f' : Functor (m := m) (n := n) G H} (e : f = f')
    (g : Functor (m := n) (n := d) H K) :
    SheafGroupoid.Bibundle.tensorIso
      (eqToIso (congrArg (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH t)) e))
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g))) ≪≫
        realizedBibundleComp SG SH SK f' g =
    realizedBibundleComp SG SH SK f g ≪≫
      eqToIso (congrArg (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SK t))
        (congrArg (fun t => t.comp g) e)) := by
  subst e
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, SheafGroupoid.Bibundle.tensorIso,
    asIso_hom, Category.comp_id]
  exact (congrArg (fun k => SheafGroupoid.Bibundle.Map.comp k (realizedBibundleComp SG SH SK f g).hom)
    (SheafGroupoid.Bibundle.map_id
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g)))).trans
    (Category.id_comp (realizedBibundleComp SG SH SK f g).hom)

/-- Equality of native functors transports the second factor through the chosen compositor. -/
theorem realizedBibundleComp_congr_right
    (f : Functor (m := m) (n := n) G H)
    {g g' : Functor (m := n) (n := d) H K} (e : g = g') :
    SheafGroupoid.Bibundle.tensorIso
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f)))
      (eqToIso (congrArg (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK t)) e)) ≪≫
        realizedBibundleComp SG SH SK f g' =
    realizedBibundleComp SG SH SK f g ≪≫
      eqToIso (congrArg (fun t => SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SK t))
        (congrArg (fun t => f.comp t) e)) := by
  subst e
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, SheafGroupoid.Bibundle.tensorIso,
    asIso_hom, Category.comp_id]
  exact (congrArg (fun k => SheafGroupoid.Bibundle.Map.comp k (realizedBibundleComp SG SH SK f g).hom)
    (SheafGroupoid.Bibundle.map_id
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SG SH f))
      (SheafGroupoid.Bibundle.functorBibundle (realizedTransformation SH SK g)))).trans
    (Category.id_comp (realizedBibundleComp SG SH SK f g).hom)

end SquareKit.SmoothNativeGroupoid.Functor

namespace SquareKit.SmoothNativeAnafunctor.Comparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (S : Span (m := m) (n := n) G SG H)

section Refinement
variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
  [IsManifold (modelWithCorners d) ∞ Y]
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
  (r : Y → S.Carrier) (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
  (comm : ∀ y, S.cover (r y) = q y)

/-- The comparison used by actual cover refinement is the coherent native compositor. -/
theorem refinementForwardComparison_eq_realizedBibundleComp :
    refinementForwardComparison G SG H SH S q hq r hr comm =
      Functor.realizedBibundleComp (Pullback.geometry G SG q hq) (coverGeometry G SG H S) SH
        (refinementFunctor G SG H S q hq r hr comm) S.functor := rfl


/-- The cover comparator retains the actual projection equation after native composition. -/
theorem refinementCoverComparison_eq_realizedBibundleComp :
    refinementCoverComparison G SG H S q hq r hr comm =
      Functor.realizedBibundleComp
        (G := Pullback.operations G SG q hq) (H := coverOperations G SG H S) (K := G)
        (Pullback.geometry G SG q hq) (coverGeometry G SG H S) SG
        (refinementFunctor G SG H S q hq r hr comm) (Pullback.projection G SG S.cover S.cover_etale) ≪≫
      eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
        (Functor.realizedTransformation (Pullback.geometry G SG q hq) SG F))
        (Pullback.refinement_projection G SG S.cover S.cover_etale q hq r hr comm)) := by
  unfold refinementCoverComparison Functor.realizedBibundleComp
  exact (Iso.trans_assoc _ _ _).symm

variable {e : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (Space e) Z]
  [IsManifold (modelWithCorners e) ∞ Z]
  (s : Z → B) (hs : IsLocalDiffeomorph (modelWithCorners e) (modelWithCorners m) ∞ s)
  (t : Z → Y) (ht : ContMDiff (modelWithCorners e) (modelWithCorners d) ∞ t)
  (ct : ∀ z, q (t z) = s z)

/-- Two actual smooth refinements compose through their proved native functor equation. -/
def refinementCompositionComparison :
    SheafGroupoid.Bibundle.tensor
      (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct)))
      (refinementBibundle G SG H S q hq r hr comm) ≅
    refinementBibundle G SG H S s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)) :=
  Functor.realizedBibundleComp (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
    (coverGeometry G SG H S) (Pullback.refinementFunctor G SG q hq s hs t ht ct)
    (refinementFunctor G SG H S q hq r hr comm) ≪≫
  eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
    (Functor.realizedTransformation (Pullback.geometry G SG s hs) (coverGeometry G SG H S) F))
    (Pullback.refinement_comp G SG S.cover S.cover_etale q hq r hr comm s hs t ht ct))

/-- Direct and successive forward refinement agree through the actual associator and native equality. -/
theorem refinementForwardComparison_comp :
    SheafGroupoid.Bibundle.tensorIso
      (refinementCompositionComparison G SG H S q hq r hr comm s hs t ht ct)
      (Iso.refl (forwardBibundle G SG H SH S)) ≪≫
      refinementForwardComparison G SG H SH S s hs (r ∘ t) (hr.comp ht)
        (fun z => (comm (t z)).trans (ct z)) =
    SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct)))
      (refinementBibundle G SG H S q hq r hr comm) (forwardBibundle G SG H SH S) ≪≫
    SheafGroupoid.Bibundle.tensorIso
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct))))
      (refinementForwardComparison G SG H SH S q hq r hr comm) ≪≫
    Functor.realizedBibundleComp (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) SH
      (Pullback.refinementFunctor G SG q hq s hs t ht ct)
      ((refinementFunctor G SG H S q hq r hr comm).comp S.functor) ≪≫
    eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
      (Functor.realizedTransformation (Pullback.geometry G SG s hs) SH F))
      (congrArg (fun F => F.comp S.functor)
        (Pullback.refinement_comp G SG S.cover S.cover_etale q hq r hr comm s hs t ht ct))) := by
  exact Functor.realizedBibundleComp_assoc_transport
    (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) (coverGeometry G SG H S) SH
    (Pullback.refinementFunctor G SG q hq s hs t ht ct)
    (refinementFunctor G SG H S q hq r hr comm) S.functor
    (Pullback.refinement_comp G SG S.cover S.cover_etale q hq r hr comm s hs t ht ct)

/-- The intermediate cover comparison needs no surjectivity of the refinement. -/
def refinementProjectionComparison :
    SheafGroupoid.Bibundle.tensor
      (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct)))
      (refinedCoverBibundle G SG q hq) ≅ refinedCoverBibundle G SG s hs :=
  Functor.realizedBibundleComp (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) SG
    (Pullback.refinementFunctor G SG q hq s hs t ht ct) (Pullback.projection G SG q hq) ≪≫
  eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
    (Functor.realizedTransformation (Pullback.geometry G SG s hs) SG F))
    (Pullback.refinement_projection G SG q hq s hs t ht ct))

/-- Successive cover comparisons equal the direct one, with the actual associator. -/
theorem refinementCoverComparison_comp :
    SheafGroupoid.Bibundle.tensorIso
      (refinementCompositionComparison G SG H S q hq r hr comm s hs t ht ct)
      (Iso.refl (coverBibundle G SG H S)) ≪≫
      refinementCoverComparison G SG H S s hs (r ∘ t) (hr.comp ht)
        (fun z => (comm (t z)).trans (ct z)) =
    SheafGroupoid.Bibundle.associator
      (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct)))
      (refinementBibundle G SG H S q hq r hr comm) (coverBibundle G SG H S) ≪≫
    SheafGroupoid.Bibundle.tensorIso
      (Iso.refl (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct))))
      (refinementCoverComparison G SG H S q hq r hr comm) ≪≫
    refinementProjectionComparison G SG q hq s hs t ht ct := by
  rw [refinementCoverComparison_eq_realizedBibundleComp,
    refinementCoverComparison_eq_realizedBibundleComp]
  exact Functor.realizedBibundleComp_assoc_equations
    (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) (coverGeometry G SG H S) SG
    (Pullback.refinementFunctor G SG q hq s hs t ht ct)
    (refinementFunctor G SG H S q hq r hr comm) (Pullback.projection G SG S.cover S.cover_etale)
    (Pullback.refinement_comp G SG S.cover S.cover_etale q hq r hr comm s hs t ht ct)
    (Pullback.refinement_projection G SG S.cover S.cover_etale q hq r hr comm)
    (Pullback.refinement_projection G SG S.cover S.cover_etale s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)))
    (Pullback.refinement_projection G SG q hq s hs t ht ct)

/-- The second forward comparison retains the direct-refinement functor equation. -/
def refinementForwardCompositeComparison :
    SheafGroupoid.Bibundle.tensor
      (SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
        (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
        (Pullback.refinementFunctor G SG q hq s hs t ht ct)))
      (refinedForwardBibundle G SG H SH S q hq r hr comm) ≅
    refinedForwardBibundle G SG H SH S s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)) :=
  Functor.realizedBibundleComp (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) SH
    (Pullback.refinementFunctor G SG q hq s hs t ht ct)
    ((refinementFunctor G SG H S q hq r hr comm).comp S.functor) ≪≫
  eqToIso (congrArg (fun F => SheafGroupoid.Bibundle.functorBibundle
    (Functor.realizedTransformation (Pullback.geometry G SG s hs) SH F))
    (congrArg (fun F => F.comp S.functor)
      (Pullback.refinement_comp G SG S.cover S.cover_etale q hq r hr comm s hs t ht ct)))

/-- Direct cancellation equals successive cancellation through the actual smooth refinements. -/
theorem refinedCoverCancellation_comp :
    refinedCoverCancellation G SG H SH S s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)) =
    SheafGroupoid.Bibundle.pullbackCancellation
      (refinementProjectionComparison G SG q hq s hs t ht ct)
      (refinementForwardCompositeComparison G SG H SH S q hq r hr comm s hs t ht ct)
      (refinedCoverCancellation G SG H SH S q hq r hr comm) := by
  exact SheafGroupoid.Bibundle.pullbackCancellation_comp
    (refinementCompositionComparison G SG H S q hq r hr comm s hs t ht ct)
    (refinementCoverComparison G SG H S q hq r hr comm)
    (refinementForwardComparison G SG H SH S q hq r hr comm)
    (coverCancellation G SG H SH S)
    (refinementProjectionComparison G SG q hq s hs t ht ct)
    (refinementForwardCompositeComparison G SG H SH S q hq r hr comm s hs t ht ct)
    (refinementCoverComparison G SG H S s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)))
    (refinementForwardComparison G SG H SH S s hs (r ∘ t) (hr.comp ht)
      (fun z => (comm (t z)).trans (ct z)))
    (refinementCoverComparison_comp G SG H S q hq r hr comm s hs t ht ct)
    (refinementForwardComparison_comp G SG H SH S q hq r hr comm s hs t ht ct)

/-- For actual refinement functors the transported forward comparison has the original whiskered endpoints. -/
theorem refinementForwardCompositeComparison_eq :
    refinementForwardCompositeComparison G SG H SH S q hq r hr comm s hs t ht ct =
    Functor.realizedBibundleComp (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq) SH
      (Pullback.refinementFunctor G SG q hq s hs t ht ct)
      ((refinementFunctor G SG H S q hq r hr comm).comp S.functor) := by
  unfold refinementForwardCompositeComparison
  simp only [eqToIso_refl, Iso.trans_refl]

end Refinement
section CommonRefinement
variable (T : Span (m := m) (n := n) G SG H)
  {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
  [IsManifold (modelWithCorners d) ∞ Y]
  (s : Y → B) (hs : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ s)
  (t : Y → S.Common G SG H T)
  (ht : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ t)
  (ct : ∀ y, S.commonCover G SG H T (t y) = s y)

/-- A further actual smooth refinement of the common cover. -/
abbrev commonRefinementFunctor := Pullback.refinementFunctor G SG
  (S.commonCover G SG H T) (S.commonCover_etale G SG H T) s hs t ht ct

/-- The supplied common-cover transformation acts through the direct refined cancellation comparisons. -/
def refinedCommonMapIso (α : Transformation G SG H S T) :
    SheafGroupoid.Bibundle.tensor (refinedCoverBibundle G SG s hs) (sheafBibundle G SG H SH S) ≅
      SheafGroupoid.Bibundle.tensor (refinedCoverBibundle G SG s hs) (sheafBibundle G SG H SH T) :=
  refinedCoverCancellation G SG H SH S s hs (fun y => (t y).val.1)
    ((SmoothEtalePullback.sheets S.cover_etale.contMDiff T.cover_etale).smooth_proj.comp ht) ct ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (NaturalTransformation.realizedModificationIso SH (Pullback.geometry G SG s hs)
      (NaturalTransformation.whiskerLeft (commonRefinementFunctor G SG H S T s hs t ht ct) α)) ≪≫
  (refinedCoverCancellation G SG H SH T s hs (fun y => (t y).val.2)
    ((SmoothEtalePullback.model_second_smooth S.cover_etale.contMDiff T.cover_etale).comp ht)
    (fun y => (t y).property.symm.trans (ct y))).symm

/-- The actual global map pulls back to the supplied native transformation on every further smooth refinement. -/
theorem mapIso_refinedCommon (α : Transformation G SG H S T) :
    SheafGroupoid.Bibundle.map (𝟙 (refinedCoverBibundle G SG s hs)) (mapIso G SG H SH S T α).hom =
      (refinedCommonMapIso G SG H SH S T s hs t ht ct α).hom := by
  let q := S.commonCover G SG H T
  let hq := S.commonCover_etale G SG H T
  let R := SheafGroupoid.Bibundle.functorBibundle (Functor.realizedTransformation
    (Pullback.geometry G SG s hs) (Pullback.geometry G SG q hq)
    (commonRefinementFunctor G SG H S T s hs t ht ct))
  let j := refinementProjectionComparison G SG q hq s hs t ht ct
  let a := SheafGroupoid.Bibundle.functorBibundleModification
    (NaturalTransformation.realizedModificationIso SH (Pullback.geometry G SG q hq) α)
  let b := SheafGroupoid.Bibundle.functorBibundleModification
    (NaturalTransformation.realizedModificationIso SH (Pullback.geometry G SG s hs)
      (NaturalTransformation.whiskerLeft (commonRefinementFunctor G SG H S T s hs t ht ct) α))
  let k := refinementForwardCompositeComparison G SG H SH S q hq (fun z => z.val.1)
    (SmoothEtalePullback.sheets S.cover_etale.contMDiff T.cover_etale).smooth_proj (fun _ => rfl)
    s hs t ht ct
  let l := refinementForwardCompositeComparison G SG H SH T q hq (fun z => z.val.2)
    (SmoothEtalePullback.model_second_smooth S.cover_etale.contMDiff T.cover_etale) (fun z => z.property.symm)
    s hs t ht ct
  have ha : SheafGroupoid.Bibundle.tensorIso (Iso.refl R) a ≪≫ l = k ≪≫ b := by
    dsimp only [k, l]
    rw [refinementForwardCompositeComparison_eq, refinementForwardCompositeComparison_eq]
    have h := NaturalTransformation.realizedBibundle_whiskerLeft
      (Pullback.geometry G SG q hq) SH (Pullback.geometry G SG s hs)
      (commonRefinementFunctor G SG H S T s hs t ht ct) α
    simpa only [R, a, b, q, hq, Functor.realizedBibundleComp, Iso.trans_assoc,
      Span.commonLeftFunctor, Span.commonRightFunctor, Pullback.commonFirst, Pullback.commonSecond,
      refinementFunctor, commonRefinementFunctor] using h
  have hS := refinedCoverCancellation_comp G SG H SH S q hq (fun z => z.val.1)
    (SmoothEtalePullback.sheets S.cover_etale.contMDiff T.cover_etale).smooth_proj (fun _ => rfl)
    s hs t ht ct
  have hT := refinedCoverCancellation_comp G SG H SH T q hq (fun z => z.val.2)
    (SmoothEtalePullback.model_second_smooth S.cover_etale.contMDiff T.cover_etale) (fun z => z.property.symm)
    s hs t ht ct
  have hc := SheafGroupoid.Bibundle.pullbackCancellation_conjugate R
    (commonCoverBibundle G SG H S T) (refinedCoverBibundle G SG s hs) j
    (commonLeftComparison G SG H SH S T) (commonRightComparison G SG H SH S T) a b k l ha
  have hcan : SheafGroupoid.Bibundle.pullbackCancellation j k (commonLeftComparison G SG H SH S T) ≪≫
      b ≪≫ (SheafGroupoid.Bibundle.pullbackCancellation j l (commonRightComparison G SG H SH S T)).symm =
      refinedCommonMapIso G SG H SH S T s hs t ht ct α := by
    have h := congrArg₂ (fun c d => c ≪≫ b ≪≫ d.symm) hS.symm hT.symm
    exact h
  have hh := congrArg Iso.hom (hc.trans hcan)
  exact (mapIso_pullback_refinement G SG H SH S T R (refinedCoverBibundle G SG s hs) j α).trans hh

end CommonRefinement

section TripleRefinement
variable (T U : Span (m := m) (n := n) G SG H)

private theorem tripleModification_comp (α : Transformation G SG H S T) (β : Transformation G SG H T U) : SheafGroupoid.Bibundle.functorBibundleModification
      (NaturalTransformation.realizedModificationIso SH
        (Pullback.geometry G SG (Transformation.compositionCover G SG H S T U)
          (Transformation.compositionCover_etale G SG H S T U))
        (NaturalTransformation.whiskerLeft (Transformation.forgetMiddle G SG H S T U)
          (Transformation.comp G SG H SH S T U α β))) =
      SheafGroupoid.Bibundle.functorBibundleModification
        (NaturalTransformation.realizedModificationIso SH
          (Pullback.geometry G SG (Transformation.compositionCover G SG H S T U)
            (Transformation.compositionCover_etale G SG H S T U))
          (NaturalTransformation.whiskerLeft (Transformation.firstPairFunctor G SG H S T U) α)) ≪≫
      SheafGroupoid.Bibundle.functorBibundleModification
        (NaturalTransformation.realizedModificationIso SH
          (Pullback.geometry G SG (Transformation.compositionCover G SG H S T U)
            (Transformation.compositionCover_etale G SG H S T U))
          (NaturalTransformation.whiskerLeft (Transformation.secondPairFunctor G SG H S T U) β)) := by
    rw [Transformation.comp_restrict]
    exact NaturalTransformation.realizedBibundleModification_comp
      (Pullback.geometry G SG (Transformation.compositionCover G SG H S T U)
        (Transformation.compositionCover_etale G SG H S T U)) SH
      (NaturalTransformation.whiskerLeft (Transformation.firstPairFunctor G SG H S T U) α)
      (NaturalTransformation.whiskerLeft (Transformation.secondPairFunctor G SG H S T U) β)

/-- On the actual triple cover, the refined map of the descended composite is the composite of refined maps. -/
theorem refinedCommonMapIso_comp (α : Transformation G SG H S T) (β : Transformation G SG H T U) :
    let q := Transformation.compositionCover G SG H S T U
    let hq := Transformation.compositionCover_etale G SG H S T U
    refinedCommonMapIso G SG H SH S T q hq (Transformation.toFirstPair G SG H S T U)
      (Transformation.toFirstPair_smooth G SG H S T U) (fun _ => rfl) α ≪≫
    refinedCommonMapIso G SG H SH T U q hq (Transformation.toSecondPair G SG H S T U)
      (Transformation.toSecondPair_smooth G SG H S T U) (fun z => z.property.symm) β =
    refinedCommonMapIso G SG H SH S U q hq (fun z => z.val.1)
      (SmoothEtalePullback.sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj
      (fun _ => rfl) (Transformation.comp G SG H SH S T U α β) := by
  dsimp only
  have hm := tripleModification_comp G SG H SH S T U α β
  let q := Transformation.compositionCover G SG H S T U
  let hq := Transformation.compositionCover_etale G SG H S T U
  let cS := refinedCoverCancellation G SG H SH S q hq
    (fun z => z.val.1.val.1)
    ((SmoothEtalePullback.sheets S.cover_etale.contMDiff U.cover_etale).smooth_proj.comp
      (SmoothEtalePullback.sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj)
    (fun _ => rfl)
  let cU := refinedCoverCancellation G SG H SH U q hq
    (fun z => z.val.1.val.2)
    ((SmoothEtalePullback.model_second_smooth S.cover_etale.contMDiff U.cover_etale).comp
      (SmoothEtalePullback.sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj)
    (fun z => z.val.1.property.symm)
  simp only [refinedCommonMapIso, Transformation.toFirstPair, Transformation.toSecondPair,
    Iso.trans_assoc, Iso.symm_self_id_assoc]
  have hh := congrArg (fun v => cS ≪≫ v ≪≫ cU.symm) hm.symm
  simpa only [cS, cU, q, hq, Iso.trans_assoc, commonRefinementFunctor,
    Transformation.firstPairFunctor, Transformation.secondPairFunctor, Transformation.forgetMiddle,
    Pullback.commonFirst] using hh

/-- The actual global bibundle map preserves the composition descended from the triple cover. -/
theorem mapIso_comp (α : Transformation G SG H S T) (β : Transformation G SG H T U) :
    mapIso G SG H SH S U (Transformation.comp G SG H SH S T U α β) =
      mapIso G SG H SH S T α ≪≫ mapIso G SG H SH T U β := by
  let q := Transformation.compositionCover G SG H S T U
  let hq := Transformation.compositionCover_etale G SG H S T U
  let E := refinedCoverBibundle G SG q hq
  have hqs : Function.Surjective q := Pullback.commonCover_surjective
    (S.commonCover G SG H U) (S.commonCover_etale G SG H U) T.cover T.cover_etale
    (Pullback.commonCover_surjective S.cover S.cover_etale U.cover U.cover_etale
      S.cover_surjective U.cover_surjective) T.cover_surjective
  have hE : SheafGroupoid.Bibundle.LeftPrincipal E := Pullback.coverBibundle_leftPrincipal G SG q hq hqs
  apply Iso.ext
  apply (tensorLeftEquivalence (N := Realization.operations H SH) E hE).fullyFaithfulFunctor.map_injective
  change (SheafGroupoid.Bibundle.TensorMaps.tensorLeftFunctor E).map
      (mapIso G SG H SH S U (Transformation.comp G SG H SH S T U α β)).hom =
    (SheafGroupoid.Bibundle.TensorMaps.tensorLeftFunctor E).map
      ((mapIso G SG H SH S T α).hom ≫ (mapIso G SG H SH T U β).hom)
  rw [CategoryTheory.Functor.map_comp]
  change SheafGroupoid.Bibundle.map (𝟙 E)
      (mapIso G SG H SH S U (Transformation.comp G SG H SH S T U α β)).hom =
    SheafGroupoid.Bibundle.Map.comp
      (SheafGroupoid.Bibundle.map (𝟙 E) (mapIso G SG H SH S T α).hom)
      (SheafGroupoid.Bibundle.map (𝟙 E) (mapIso G SG H SH T U β).hom)
  rw [mapIso_refinedCommon G SG H SH S U q hq (fun z => z.val.1)
    (SmoothEtalePullback.sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj
    (fun _ => rfl) (Transformation.comp G SG H SH S T U α β)]
  rw [mapIso_refinedCommon G SG H SH S T q hq (Transformation.toFirstPair G SG H S T U)
    (Transformation.toFirstPair_smooth G SG H S T U) (fun _ => rfl) α]
  rw [mapIso_refinedCommon G SG H SH T U q hq (Transformation.toSecondPair G SG H S T U)
    (Transformation.toSecondPair_smooth G SG H S T U) (fun z => z.property.symm) β]
  have hh := congrArg Iso.hom (refinedCommonMapIso_comp G SG H SH S T U α β)
  exact hh.symm

/-- Native recovery retains the actual descended transformation composition. -/
theorem nativeMap_comp (α : Transformation G SG H S T) (β : Transformation G SG H T U) :
    nativeMap G SG H SH S U (Transformation.comp G SG H SH S T U α β) =
      (nativeMap G SG H SH S T α).comp (nativeMap G SG H SH T U β) := by
  change SmoothNativeBibundle.Recovery.recoverMap G SG
      (mapIso G SG H SH S U (Transformation.comp G SG H SH S T U α β)).hom =
    (SmoothNativeBibundle.Recovery.recoverMap G SG (mapIso G SG H SH S T α).hom).comp
      (SmoothNativeBibundle.Recovery.recoverMap G SG (mapIso G SG H SH T U β).hom)
  rw [mapIso_comp]
  exact SmoothNativeBibundle.Recovery.recoverMap_comp G SG _ _

end TripleRefinement

/-- The actual global map of the common-cover identity is the identity bibundle isomorphism. -/
theorem mapIso_ident : mapIso G SG H SH S S (Transformation.ident G SG H S) =
    Iso.refl (sheafBibundle G SG H SH S) := by
  have h := mapIso_comp G SG H SH S S S (Transformation.ident G SG H S) (Transformation.ident G SG H S)
  rw [Transformation.ident_comp] at h
  apply Iso.ext
  apply (cancel_epi (mapIso G SG H SH S S (Transformation.ident G SG H S)).hom).1
  have hh := congrArg Iso.hom h
  simpa only [Iso.trans_hom, Iso.refl_hom, Category.comp_id] using hh.symm

/-- Native recovery retains the actual common-cover identity transformation. -/
theorem nativeMap_ident : nativeMap G SG H SH S S (Transformation.ident G SG H S) =
    SmoothNativeBibundle.Map.ident (nativeBibundle G SG H SH S) := by
  change SmoothNativeBibundle.Recovery.recoverMap G SG
    (mapIso G SG H SH S S (Transformation.ident G SG H S)).hom = _
  rw [mapIso_ident]
  exact SmoothNativeBibundle.Recovery.recoverMap_ident G SG

/-- Smooth cover spans act functorially through the actual global bibundle maps. -/
def sheafMappingFunctor :
    letI := mappingCategory G SG H SH
    Span (m := m) (n := n) G SG H ⥤ SheafGroupoid.Bibundle (Realization.operations G SG) (Realization.operations H SH) := by
  letI := mappingCategory G SG H SH
  exact {
    obj S := sheafBibundle G SG H SH S
    map {S T} α := (mapIso G SG H SH S T α).hom
    map_id S := by
      have h := congrArg Iso.hom (mapIso_ident G SG H SH S)
      exact h
    map_comp {S T U} α β := by
      have h := congrArg Iso.hom (mapIso_comp G SG H SH S T U α β)
      exact h }

/-- The actual mapping functor is fully faithful on arbitrary supplied common-cover transformations. -/
def sheafMappingFullyFaithful :
    letI := mappingCategory G SG H SH
    (sheafMappingFunctor G SG H SH).FullyFaithful := by
  letI := mappingCategory G SG H SH
  exact {
    preimage {S T} f := (sheafHomEquiv G SG H SH S T).symm f
    map_preimage {S T} f := (sheafHomEquiv G SG H SH S T).apply_symm_apply f
    preimage_map {S T} α := (sheafHomEquiv G SG H SH S T).symm_apply_apply α }

end SquareKit.SmoothNativeAnafunctor.Comparison

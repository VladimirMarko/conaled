import SquareKit.TopologicalProperBaseChange
import SquareKit.SmoothNativeAnafunctorBicategory

/-! Bourbaki properness and the actual étale-cover groupoids. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Properness
open ManifoldRealization
open scoped Manifold ContDiff
variable {m n : ℕ} {B C X : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace X] [ChartedSpace (Space n) X] [IsManifold (modelWithCorners n) ∞ X]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))

/-- Bourbaki properness concerns the full source-target map, including isotropy arrows. -/
def Proper : Prop := IsProperMap (fun a : C => (G.source a,G.target a))

variable (p : X → B) (hp : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners m) ∞ p)

abbrev AnchorPullback := TopologicalProperBaseChange.Pullback
  (fun a : C => (G.source a,G.target a)) (Prod.map p p)

/-- The iterated smooth arrow model has exactly the ordinary source-target pullback topology. -/
def arrowHomeomorph : Pullback.Arrow G SG p hp ≃ₜ AnchorPullback G p where
  toFun a := ⟨(Pullback.middle G SG p hp a,
    (Pullback.source G SG p hp a,Pullback.target G SG p hp a)),
    Prod.ext (Pullback.source_eq G SG p hp a).symm (Pullback.target_eq G SG p hp a)⟩
  invFun z := Pullback.arrow G SG p hp z.val.2.1 z.val.1 z.val.2.2
    (congrArg Prod.fst z.property).symm (congrArg Prod.snd z.property)
  left_inv a := rfl
  right_inv z := rfl
  continuous_toFun := ((Pullback.middle_smooth G SG p hp).continuous.prodMk
    ((Pullback.source_etale G SG p hp).contMDiff.continuous.prodMk
      (Pullback.target_etale G SG p hp).contMDiff.continuous)).subtype_mk _
  continuous_invFun := by
    change Continuous (fun z : AnchorPullback G p =>
      (⟨(⟨(z.val.2.1,z.val.1),(congrArg Prod.fst z.property).symm⟩,z.val.2.2),
        congrArg Prod.snd z.property⟩ : Pullback.Arrow G SG p hp))
    fun_prop

/-- Any étale change of object manifold preserves properness; the cover need not be surjective. -/
theorem pullback (hG : Proper G) : Proper (Pullback.operations G SG p hp) :=
  (TopologicalProperBaseChange.second_isProperMap
    (fun a : C => (G.source a,G.target a)) (Prod.map p p) hG
    (hp.contMDiff.continuous.prodMap hp.contMDiff.continuous)).comp (arrowHomeomorph G SG p hp).isProperMap

/-- A surjective étale cover also reflects properness, without a Hausdorff assumption. -/
theorem pullback_iff (surj : Function.Surjective p) :
    Proper (Pullback.operations G SG p hp) ↔ Proper G := by
  refine ⟨fun h => ?_, pullback G SG p hp⟩
  have hq : IsOpenQuotientMap p := ⟨surj,hp.contMDiff.continuous,hp.isLocalHomeomorph.isOpenMap⟩
  apply TopologicalProperBaseChange.isProperMap_of_second
    (fun a : C => (G.source a,G.target a)) (Prod.map p p)
    (SG.source_etale.contMDiff.continuous.prodMk SG.target_etale.contMDiff.continuous)
    (hq.prodMap hq).isQuotientMap
  exact h.comp (arrowHomeomorph G SG p hp).symm.isProperMap

end SquareKit.SmoothNativeGroupoid.Properness

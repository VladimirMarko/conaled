import SquareKit.SmoothNativeGroupoidPullback
import SquareKit.SheafGroupoidAtlasInvariance
import SquareKit.SheafGroupoidBibundleEquivalence

/-! The actual cover pullback manifold supplies the represented arrow chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Pullback
open CategoryTheory CategoryTheory.Limits

section Nested
variable {D : Type*} [Category D] [HasBinaryProducts D]
  {X B A S T : D} {p : X ⟶ B} {s t : A ⟶ B}
  {u : S ⟶ X} {a : S ⟶ A} {v : T ⟶ S} {w : T ⟶ X}

/-- Two endpoint pullbacks give the full arrow chart square over the pair of endpoints. -/
theorem nested_chart_square (h₁ : IsPullback u a p s) (h₂ : IsPullback v w (a ≫ t) p) :
    IsPullback (v ≫ a) (prod.lift (v ≫ u) w) (prod.lift s t) (prod.map p p) where
  w := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc]
      rw [← h₁.w]
    · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]
      exact h₂.w
  isLimit' := ⟨PullbackCone.isLimitAux' _ (fun c => by
    have hs : (c.snd ≫ prod.fst) ≫ p = c.fst ≫ s := by
      simpa using (congrArg (fun z => z ≫ prod.fst) c.condition).symm
    have ht : c.fst ≫ t = (c.snd ≫ prod.snd) ≫ p := by
      simpa using congrArg (fun z => z ≫ prod.snd) c.condition
    let l₁ := h₁.lift (c.snd ≫ prod.fst) c.fst hs
    have he : l₁ ≫ (a ≫ t) = (c.snd ≫ prod.snd) ≫ p := by
      rw [← Category.assoc, h₁.lift_snd]
      exact ht
    let l₂ := h₂.lift l₁ (c.snd ≫ prod.snd) he
    refine ⟨l₂,?_,?_,?_⟩
    · change l₂ ≫ (v ≫ a) = c.fst
      rw [← Category.assoc, h₂.lift_fst, h₁.lift_snd]
    · change l₂ ≫ prod.lift (v ≫ u) w = c.snd
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst]
        rw [← Category.assoc, h₂.lift_fst, h₁.lift_fst]
      · simp only [Category.assoc, prod.lift_snd]
        exact h₂.lift_snd _ _ _
    · intro z hz₁ hz₂
      change z ≫ (v ≫ a) = c.fst at hz₁
      change z ≫ prod.lift (v ≫ u) w = c.snd at hz₂
      apply h₂.hom_ext
      · rw [h₂.lift_fst]
        apply h₁.hom_ext
        · rw [h₁.lift_fst]
          simpa using congrArg (fun k => k ≫ prod.fst) hz₂
        · rw [h₁.lift_snd]
          exact (Category.assoc _ _ _).trans hz₁
      · rw [h₂.lift_snd]
        simpa using congrArg (fun k => k ≫ prod.snd) hz₂)⟩
end Nested

open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {B C X : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace X] [ChartedSpace (Space n) X] [IsManifold (modelWithCorners n) ∞ X]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (p : X → B) (hp : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners m) ∞ p)

abbrev sourceProjectionHom := map (n := n) (m := n) (fun z : SourceArrow G SG p hp => z.val.1)
  (sheets hp.contMDiff SG.source_etale).smooth_proj
abbrev sourceMiddleHom := map (fun z : SourceArrow G SG p hp => z.val.2)
  (model_second_smooth hp.contMDiff SG.source_etale)
abbrev outerProjectionHom := map (n := n) (m := n) (fun z : Arrow G SG p hp => z.val.1)
  (sheets (sourceArrowTarget_etale G SG p hp).contMDiff hp).smooth_proj
abbrev sourceHom := map (source G SG p hp) (source_etale G SG p hp).contMDiff
abbrev targetHom := map (target G SG p hp) (target_etale G SG p hp).contMDiff
abbrev middleHom := map (middle G SG p hp) (middle_smooth G SG p hp)

theorem represented_chart_square : IsPullback (middleHom G SG p hp)
    (prod.lift (sourceHom G SG p hp) (targetHom G SG p hp))
    (prod.lift (Realization.source G SG) (Realization.target G SG))
    (prod.map (map p hp.contMDiff) (map p hp.contMDiff)) := by
  have h₁ := model_isPullback hp.contMDiff SG.source_etale
  have h₂ := model_isPullback (sourceArrowTarget_etale G SG p hp).contMDiff hp
  have ht : map (sourceArrowTarget G SG p hp) (sourceArrowTarget_etale G SG p hp).contMDiff =
      sourceMiddleHom G SG p hp ≫ Realization.target G SG := by
    rw [sourceMiddleHom, Realization.target, ← map_comp]
    rfl
  rw [ht] at h₂
  have h := nested_chart_square h₁ h₂
  have hm : outerProjectionHom G SG p hp ≫ sourceMiddleHom G SG p hp = middleHom G SG p hp := by
    rw [outerProjectionHom, sourceMiddleHom, ← map_comp]
    rfl
  have hs : outerProjectionHom G SG p hp ≫ sourceProjectionHom G SG p hp = sourceHom G SG p hp := by
    rw [outerProjectionHom, sourceProjectionHom, ← map_comp]
    rfl
  change IsPullback (outerProjectionHom G SG p hp ≫ sourceMiddleHom G SG p hp)
    (prod.lift (outerProjectionHom G SG p hp ≫ sourceProjectionHom G SG p hp) (targetHom G SG p hp)) _ _ at h
  rw [hm,hs] at h
  exact h

/-- No chart representation is supplied: its universal property is the proved nested pullback square. -/
def representedChart : SheafGroupoid.Chart (Realization.operations G SG) (map p hp.contMDiff) (map p hp.contMDiff) where
  coordinates := object n (Arrow G SG p hp)
  source := sourceHom G SG p hp
  target := targetHom G SG p hp
  assembly := middleHom G SG p hp
  isPullback := represented_chart_square G SG p hp

/-- The actual projection is fully faithful over every sheaf parameter, not only real points. -/
def realizedProjectionFullyFaithful (Y : Sheaf SmoothOpenSite.topology Type) :
    (Functor.realizedFunctor (geometry G SG p hp) SG (projection G SG p hp) Y).FullyFaithful where
  preimage {x y} a :=
    let b := ((representedChart G SG p hp).arrowEquiv x.map y.map).symm a
    ⟨b.val,b.property.1,b.property.2⟩
  map_preimage {x y} a := by
    apply SheafGroupoid.Operations.Arrow.ext
    exact congrArg SheafGroupoid.Operations.Arrow.map
      (((representedChart G SG p hp).arrowEquiv x.map y.map).apply_symm_apply a)
  preimage_map {x y} a := by
    apply SheafGroupoid.Operations.Arrow.ext
    exact congrArg Subtype.val (((representedChart G SG p hp).arrowEquiv x.map y.map).symm_apply_apply
      ⟨a.map,a.source,a.target⟩)

abbrev coverTransformation := Functor.realizedTransformation (geometry G SG p hp) SG (projection G SG p hp)

include hp in
theorem coverLocallyGenerating (hs : Function.Surjective p) :
    StackLocalGeneration.LocallyGenerating (SheafCover.topology (J := SmoothOpenSite.topology))
      (coverTransformation G SG p hp) := by
  let : Presheaf.IsLocallySurjective SmoothOpenSite.topology (map p hp.contMDiff).hom :=
    SmoothEtaleMaps.map_isLocallySurjective p hp hs
  intro Y x
  obtain ⟨Z,f,z,hf,hz⟩ := SheafCover.cover_pullback (map p hp.contMDiff) x.map
  refine ⟨Z,f,⟨Z,f,hf,Sieve.ofArrows_mk _ _ ()⟩,⟨z⟩,⟨eqToIso ?_⟩⟩
  exact congrArg SheafGroupoid.Operations.Object.mk hz

open scoped CategoryTheory.Pseudofunctor.StrongTrans
/-- The geometric cover gives an invertible bibundle by the established full-arrow completion theorem. -/
theorem coverBibundle_leftPrincipal (hs : Function.Surjective p) :
    SheafGroupoid.Bibundle.LeftPrincipal
      (SheafGroupoid.Bibundle.functorBibundle (coverTransformation G SG p hp)) :=
  SheafGroupoid.Bibundle.functor_leftPrincipal (coverTransformation G SG p hp)
    (realizedProjectionFullyFaithful G SG p hp) (coverLocallyGenerating G SG p hp hs)

end SquareKit.SmoothNativeGroupoid.Pullback

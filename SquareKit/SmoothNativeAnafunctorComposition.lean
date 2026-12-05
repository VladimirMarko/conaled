import SquareKit.SmoothNativeAnafunctorObjectComparison

/-! Actual composition of smooth cover spans by pullback of the second cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor.Composition
open ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff

section Lift
variable {d n e : ℕ} {U V O A Y : Type}
  [TopologicalSpace U] [ChartedSpace (Space d) U] [IsManifold (modelWithCorners d) ∞ U]
  [TopologicalSpace V] [ChartedSpace (Space d) V] [IsManifold (modelWithCorners d) ∞ V]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace Y] [ChartedSpace (Space e) Y] [IsManifold (modelWithCorners e) ∞ Y]
  (L : Operations U V) [L.Laws] (SL : L.Geometry (n := d))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (p : Y → O) (hp : IsLocalDiffeomorph (modelWithCorners e) (modelWithCorners n) ∞ p)
  (F : Functor (m := d) (n := n) L H)
  (r : U → Y) (hr : ContMDiff (modelWithCorners d) (modelWithCorners e) ∞ r)
  (comm : ∀ x, p (r x) = F.obj x)

/-- A smooth object lift determines a functor to the actual pullback groupoid. -/
def liftFunctor : Functor (m := d) (n := e) L (Pullback.operations H SH p hp) where
  obj := r
  map a := Pullback.arrow H SH p hp (r (L.source a)) (F.map a) (r (L.target a))
    ((comm _).trans (F.source a).symm) ((F.target a).trans (comm _).symm)
  obj_smooth := hr
  map_smooth := Pullback.lift_smooth H SH p hp _ _ _ _ _
    (hr.comp SL.source_etale.contMDiff) F.map_smooth (hr.comp SL.target_etale.contMDiff)
  source _ := rfl
  target _ := rfl
  unit x := by
    apply Pullback.arrow_ext H SH p hp
    · exact congrArg r (Operations.Laws.unit_source (G := L) x)
    · exact (F.unit x).trans (congrArg H.unit (comm x).symm)
    · exact congrArg r (Operations.Laws.unit_target (G := L) x)
  composition a b h := by
    apply Pullback.arrow_ext H SH p hp
    · exact congrArg r (Operations.Laws.comp_source (G := L) a b h)
    · exact F.composition a b h
    · exact congrArg r (Operations.Laws.comp_target (G := L) a b h)

end Lift

variable {m n k : ℕ} {B C O A D J : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace D] [ChartedSpace (Space k) D] [IsManifold (modelWithCorners k) ∞ D]
  [TopologicalSpace J] [ChartedSpace (Space k) J] [IsManifold (modelWithCorners k) ∞ J]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (K : Operations D J) [K.Laws]
  (S : Span (m := m) (n := n) G SG H) (T : Span (m := n) (n := k) H SH K)

/-- The composite uses the ordinary compatibility equation, with the justified étale pullback atlas. -/
abbrev Carrier := Model S.functor.obj_smooth T.cover_etale

def cover (z : Carrier G SG H SH K S T) : B := S.cover z.val.1

theorem cover_etale : IsLocalDiffeomorph (modelWithCorners S.dimension) (modelWithCorners m) ∞
    (cover G SG H SH K S T) := fun z =>
  (model_first_localDiffeomorph S.functor.obj_smooth T.cover_etale z).comp
    (modelWithCorners m) B (S.cover_etale z.val.1)

theorem first_surjective : Function.Surjective (fun z : Carrier G SG H SH K S T => z.val.1) := by
  intro x
  obtain ⟨y, hy⟩ := T.cover_surjective (S.functor.obj x)
  exact ⟨⟨(x,y),hy.symm⟩,rfl⟩

theorem cover_surjective : Function.Surjective (cover G SG H SH K S T) :=
  S.cover_surjective.comp (first_surjective G SG H SH K S T)

abbrev firstFunctor := Pullback.refinementFunctor G SG S.cover S.cover_etale
  (cover G SG H SH K S T) (cover_etale G SG H SH K S T)
  (fun z : Carrier G SG H SH K S T => z.val.1)
  (sheets S.functor.obj_smooth T.cover_etale).smooth_proj (fun _ => rfl)

/-- The second projection and the first span's arrow map give a functor on the composite cover. -/
def secondFunctor : Functor (m := S.dimension) (n := T.dimension)
    (Pullback.operations G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T))
    (Pullback.operations H SH T.cover T.cover_etale) :=
  liftFunctor _ (Pullback.geometry G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T))
    H SH T.cover T.cover_etale ((firstFunctor G SG H SH K S T).comp S.functor)
    (fun z : Carrier G SG H SH K S T => z.val.2)
    (model_second_smooth S.functor.obj_smooth T.cover_etale) (fun z => z.property.symm)

/-- Actual anafunctor composition, built from the pullback cover and derived functor. -/
def span : Span (m := m) (n := k) G SG K where
  dimension := S.dimension
  Carrier := Carrier G SG H SH K S T
  cover := cover G SG H SH K S T
  cover_etale := cover_etale G SG H SH K S T
  cover_surjective := cover_surjective G SG H SH K S T
  functor := (secondFunctor G SG H SH K S T).comp T.functor

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable (SK : K.Geometry (n := k))

/-- The square of actual functors commutes on objects and arrows. -/
theorem second_projection :
    (secondFunctor G SG H SH K S T).comp (Pullback.projection H SH T.cover T.cover_etale) =
      (firstFunctor G SG H SH K S T).comp S.functor := by
  apply SmoothNativeGroupoid.Functor.ext
  · exact funext (fun z => z.property.symm)
  · rfl

abbrev secondBibundle := SheafGroupoid.Bibundle.functorBibundle
  (Functor.realizedTransformation
    (Pullback.geometry G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T))
    (Pullback.geometry H SH T.cover T.cover_etale) (secondFunctor G SG H SH K S T))

/-- The commuting square identifies the two actual composites of functor bibundles. -/
def secondProjectionComparison :
    SheafGroupoid.Bibundle.tensor (secondBibundle G SG H SH K S T) (Comparison.coverBibundle H SH K T) ≅
    Comparison.refinedForwardBibundle G SG H SH S (cover G SG H SH K S T)
      (cover_etale G SG H SH K S T) (fun z => z.val.1)
      (sheets S.functor.obj_smooth T.cover_etale).smooth_proj (fun _ => rfl) :=
  Functor.realizedBibundleComp
    (Pullback.geometry G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T))
    (Pullback.geometry H SH T.cover T.cover_etale) SH (secondFunctor G SG H SH K S T)
    (Pullback.projection H SH T.cover T.cover_etale) ≪≫
  SheafGroupoid.Bibundle.functorBibundleModification
    (eqToIso (congrArg
      (Functor.realizedTransformation
        (Pullback.geometry G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T)) SH)
      (second_projection G SG H SH K S T)))

/-- On the actual composite cover, tensoring the two span bibundles recovers its forward functor. -/
def coverTensorComparison :
    SheafGroupoid.Bibundle.tensor
      (Comparison.coverBibundle G SG K (span G SG H SH K S T))
      (SheafGroupoid.Bibundle.tensor (Comparison.sheafBibundle G SG H SH S)
        (Comparison.sheafBibundle H SH K SK T)) ≅
    Comparison.forwardBibundle G SG K SK (span G SG H SH K S T) :=
  (SheafGroupoid.Bibundle.associator _ _ _).symm ≪≫
  SheafGroupoid.Bibundle.tensorIso
    (Comparison.refinedCoverCancellation G SG H SH S (cover G SG H SH K S T)
      (cover_etale G SG H SH K S T) (fun z => z.val.1)
      (sheets S.functor.obj_smooth T.cover_etale).smooth_proj (fun _ => rfl))
    (Iso.refl _) ≪≫
  SheafGroupoid.Bibundle.tensorIso (secondProjectionComparison G SG H SH K S T).symm (Iso.refl _) ≪≫
  SheafGroupoid.Bibundle.associator _ _ _ ≪≫
  SheafGroupoid.Bibundle.tensorIso (Iso.refl _) (Comparison.coverCancellation H SH K SK T) ≪≫
  Functor.realizedBibundleComp
    (Pullback.geometry G SG (cover G SG H SH K S T) (cover_etale G SG H SH K S T))
    (Pullback.geometry H SH T.cover T.cover_etale) SK (secondFunctor G SG H SH K S T) T.functor

/-- The actual pullback-span composite represents the actual balanced tensor. -/
def tensorComparison :
    SheafGroupoid.Bibundle.tensor (Comparison.sheafBibundle G SG H SH S)
      (Comparison.sheafBibundle H SH K SK T) ≅
    Comparison.sheafBibundle G SG K SK (span G SG H SH K S T) :=
  (Comparison.tensorLeftEquivalence
    (Comparison.coverBibundle G SG K (span G SG H SH K S T))
    (Comparison.cover_leftPrincipal G SG K (span G SG H SH K S T))).fullyFaithfulFunctor.preimageIso
    (coverTensorComparison G SG H SH K S T SK ≪≫
      (Comparison.coverCancellation G SG K SK (span G SG H SH K S T)).symm)

/-- The identity span uses the identity cover and its actual pullback projection. -/
def identity : Span (m := m) (n := m) G SG G where
  dimension := m
  Carrier := B
  cover := id
  cover_etale := (Diffeomorph.refl (modelWithCorners m) B ∞).isLocalDiffeomorph
  cover_surjective := Function.surjective_id
  functor := Pullback.projection G SG id (Diffeomorph.refl (modelWithCorners m) B ∞).isLocalDiffeomorph

/-- The actual identity-cover span gives the identity bibundle by the cover's coevaluation. -/
def identityComparison : Comparison.sheafBibundle G SG G SG (identity G SG) ≅
    SheafGroupoid.Bibundle.identity (SmoothNativeGroupoid.Realization.operations G SG) :=
  SheafGroupoid.Bibundle.oppositeEvaluationIso
    (Comparison.coverBibundle G SG G (identity G SG)) (Comparison.cover_leftPrincipal G SG G (identity G SG))

end SquareKit.SmoothNativeAnafunctor.Composition

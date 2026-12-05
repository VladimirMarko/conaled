import SquareKit.SmoothNativeAnafunctorDescent

/-! Actual common-cover transformations and their smooth descended composition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeAnafunctor
open CategoryTheory ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (S T U : Span (m := m) (n := n) G SG H)

/-- A transformation has smooth arrow components on the actual common cover. -/
abbrev Transformation := NaturalTransformation (S.commonLeftFunctor G SG H T) (S.commonRightFunctor G SG H T)

namespace Transformation
abbrev CompositionCover := Pullback.Common (S.commonCover G SG H U) (S.commonCover_etale G SG H U)
  T.cover T.cover_etale
abbrev compositionCover := Pullback.commonCover (S.commonCover G SG H U) (S.commonCover_etale G SG H U)
  T.cover T.cover_etale
abbrev compositionCover_etale := Pullback.commonCover_etale (S.commonCover G SG H U)
  (S.commonCover_etale G SG H U) T.cover T.cover_etale

def toFirstPair (z : CompositionCover G SG H S T U) : S.Common G SG H T :=
  ⟨(z.val.1.val.1,z.val.2),z.property⟩

def toSecondPair (z : CompositionCover G SG H S T U) : T.Common G SG H U :=
  ⟨(z.val.2,z.val.1.val.2),z.property.symm.trans z.val.1.property⟩

theorem toFirstPair_smooth : ContMDiff (modelWithCorners S.dimension) (modelWithCorners S.dimension) ∞
    (toFirstPair G SG H S T U) :=
  modelLift_smooth S.cover_etale.contMDiff T.cover_etale
    (fun z : CompositionCover G SG H S T U => z.val.1.val.1) (fun z => z.val.2) _
    ((sheets S.cover_etale.contMDiff U.cover_etale).smooth_proj.comp
      (sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj)
    (model_second_smooth (S.commonCover_etale G SG H U).contMDiff T.cover_etale).continuous

theorem toSecondPair_smooth : ContMDiff (modelWithCorners S.dimension) (modelWithCorners T.dimension) ∞
    (toSecondPair G SG H S T U) :=
  modelLift_smooth T.cover_etale.contMDiff U.cover_etale
    (fun z : CompositionCover G SG H S T U => z.val.2) (fun z => z.val.1.val.2) _
    (model_second_smooth (S.commonCover_etale G SG H U).contMDiff T.cover_etale)
    ((model_second_smooth S.cover_etale.contMDiff U.cover_etale).comp
      (sheets (S.commonCover_etale G SG H U).contMDiff T.cover_etale).smooth_proj).continuous

def firstPairFunctor := Pullback.refinementFunctor G SG
  (S.commonCover G SG H T) (S.commonCover_etale G SG H T)
  (compositionCover G SG H S T U) (compositionCover_etale G SG H S T U)
  (toFirstPair G SG H S T U) (toFirstPair_smooth G SG H S T U) (fun _ => rfl)

def secondPairFunctor := Pullback.refinementFunctor G SG
  (T.commonCover G SG H U) (T.commonCover_etale G SG H U)
  (compositionCover G SG H S T U) (compositionCover_etale G SG H S T U)
  (toSecondPair G SG H S T U) (toSecondPair_smooth G SG H S T U) (fun z => z.property.symm)

abbrev forgetMiddle := Pullback.commonFirst G SG (S.commonCover G SG H U)
  (S.commonCover_etale G SG H U) T.cover T.cover_etale

/-- Compose over three actual lifts; the middle functor agrees on objects and all arrows. -/
def liftedComposite (α : Transformation G SG H S T) (β : Transformation G SG H T U) :
    NaturalTransformation
      ((forgetMiddle G SG H S T U).comp (S.commonLeftFunctor G SG H U))
      ((forgetMiddle G SG H S T U).comp (S.commonRightFunctor G SG H U)) :=
  NaturalTransformation.comp SH
    (NaturalTransformation.whiskerLeft (firstPairFunctor G SG H S T U) α)
    (NaturalTransformation.whiskerLeft (secondPairFunctor G SG H S T U) β)

/-- The smooth composite is recovered through the genuine surjective étale middle-forgetting map. -/
def comp (α : Transformation G SG H S T) (β : Transformation G SG H T U) : Transformation G SG H S U :=
  (Pullback.commonFirstDescentEquiv G SG (S.commonCover G SG H U) (S.commonCover_etale G SG H U)
    T.cover T.cover_etale T.cover_surjective (S.commonLeftFunctor G SG H U) (S.commonRightFunctor G SG H U)).symm
      (liftedComposite G SG H SH S T U α β)

@[simp] theorem comp_restrict (α : Transformation G SG H S T) (β : Transformation G SG H T U) :
    NaturalTransformation.whiskerLeft (forgetMiddle G SG H S T U) (comp G SG H SH S T U α β) =
      liftedComposite G SG H SH S T U α β :=
  (Pullback.commonFirstDescentEquiv G SG (S.commonCover G SG H U) (S.commonCover_etale G SG H U)
    T.cover T.cover_etale T.cover_surjective (S.commonLeftFunctor G SG H U)
      (S.commonRightFunctor G SG H U)).apply_symm_apply _

/-- The composite uses any chosen middle lift, with the actual noncommutative arrow order. -/
theorem comp_app (α : Transformation G SG H S T) (β : Transformation G SG H T U)
    (z : CompositionCover G SG H S T U) :
    (comp G SG H SH S T U α β).app z.val.1 =
      H.comp (α.app (toFirstPair G SG H S T U z)) (β.app (toSecondPair G SG H S T U z))
        ((α.target (toFirstPair G SG H S T U z)).trans (β.source (toSecondPair G SG H S T U z)).symm) :=
  congrArg (fun γ => γ.app z) (comp_restrict G SG H SH S T U α β)

private theorem native_comp_congr {a a' b b' : A} (ha : a = a') (hb : b = b')
    (hab : H.target a = H.source b) (hab' : H.target a' = H.source b') :
    H.comp a b hab = H.comp a' b' hab' := by
  cases ha
  cases hb
  rfl

theorem comp_assoc (V : Span (m := m) (n := n) G SG H)
    (α : Transformation G SG H S T) (β : Transformation G SG H T U) (γ : Transformation G SG H U V) :
    comp G SG H SH S U V (comp G SG H SH S T U α β) γ =
      comp G SG H SH S T V α (comp G SG H SH T U V β γ) := by
  apply NaturalTransformation.ext
  funext x
  obtain ⟨t,ht⟩ := T.cover_surjective (S.cover x.val.1)
  obtain ⟨u,hu⟩ := U.cover_surjective (S.cover x.val.1)
  let z₁ : CompositionCover G SG H S U V := ⟨(x,u),hu.symm⟩
  let z₂ : CompositionCover G SG H S T U := ⟨(⟨(x.val.1,u),hu.symm⟩,t),ht.symm⟩
  let z₃ : CompositionCover G SG H S T V := ⟨(x,t),ht.symm⟩
  let z₄ : CompositionCover G SG H T U V :=
    ⟨(⟨(t,x.val.2),ht.trans x.property⟩,u),ht.trans hu.symm⟩
  have h₁ := comp_app G SG H SH S U V (comp G SG H SH S T U α β) γ z₁
  have h₂ := comp_app G SG H SH S T U α β z₂
  have h₃ := comp_app G SG H SH S T V α (comp G SG H SH T U V β γ) z₃
  have h₄ := comp_app G SG H SH T U V β γ z₄
  dsimp only [toFirstPair,toSecondPair,z₁,z₂,z₃,z₄] at h₁ h₂ h₃ h₄
  rw [h₁,h₃]
  apply Eq.trans (native_comp_congr H h₂ rfl _ _)
  apply Eq.trans _ (native_comp_congr H rfl h₄.symm _ _)
  all_goals first
    | exact Operations.Laws.assoc (G := H) _ _ _ _ _
    | (rw [Operations.Laws.comp_target];
       exact (β.target ⟨(t,u),ht.trans hu.symm⟩).trans (γ.source ⟨(u,x.val.2),hu.trans x.property⟩).symm)
    | (rw [Operations.Laws.comp_source];
       exact (α.target ⟨(x.val.1,t),ht.symm⟩).trans (β.source ⟨(t,u),ht.trans hu.symm⟩).symm)

def identityArrow (z : S.Common G SG H S) : Pullback.Arrow G SG S.cover S.cover_etale :=
  Pullback.arrow G SG S.cover S.cover_etale z.val.1 (G.unit (S.cover z.val.1)) z.val.2
    (Operations.Laws.unit_source _).symm ((Operations.Laws.unit_target _).trans z.property)

theorem identityArrow_smooth : ContMDiff (modelWithCorners S.dimension) (modelWithCorners S.dimension) ∞
    (identityArrow G SG H S) :=
  Pullback.lift_smooth G SG S.cover S.cover_etale (fun z : S.Common G SG H S => z.val.1)
    (fun z : S.Common G SG H S => G.unit (S.cover z.val.1)) (fun z : S.Common G SG H S => z.val.2) _ _
    (sheets S.cover_etale.contMDiff S.cover_etale).smooth_proj
    (SG.unit_smooth.comp (S.cover_etale.contMDiff.comp (sheets S.cover_etale.contMDiff S.cover_etale).smooth_proj))
    (model_second_smooth S.cover_etale.contMDiff S.cover_etale)

/-- The identity compares two lifts using the actual unit-labelled pullback arrow. -/
def identityChange : NaturalTransformation
    (Pullback.commonFirst G SG S.cover S.cover_etale S.cover S.cover_etale)
    (Pullback.commonSecond G SG S.cover S.cover_etale S.cover S.cover_etale) where
  app := identityArrow G SG H S
  smooth := identityArrow_smooth G SG H S
  source _ := rfl
  target _ := rfl
  naturality a := by
    refine Pullback.arrow_ext G SG S.cover S.cover_etale ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    change G.comp (Pullback.middle G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a)
        (G.unit (S.cover (Pullback.target G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a).val.1)) _ =
      G.comp (G.unit (S.cover (Pullback.source G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a).val.1))
        (Pullback.middle G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a) _
    have hl := Operations.Laws.comp_id (G := G)
      (Pullback.middle G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a)
    have hr := Operations.Laws.id_comp (G := G)
      (Pullback.middle G SG (S.commonCover G SG H S) (S.commonCover_etale G SG H S) a)
    simpa only [Pullback.target_eq,← Pullback.source_eq,Span.commonCover,Pullback.commonCover] using hl.trans hr.symm

def ident : Transformation G SG H S S :=
  NaturalTransformation.whiskerRight (identityChange G SG H S) S.functor

@[simp] theorem ident_diagonal (x : S.Carrier) :
    (ident G SG H S).app ⟨(x,x),rfl⟩ = H.unit (S.functor.obj x) :=
  S.functor.unit x

@[simp] theorem ident_comp (α : Transformation G SG H S T) :
    comp G SG H SH S S T (ident G SG H S) α = α := by
  apply NaturalTransformation.ext
  funext x
  let z : CompositionCover G SG H S S T := ⟨(x,x.val.1),rfl⟩
  have h := comp_app G SG H SH S S T (ident G SG H S) α z
  have hi := (ident_diagonal G SG H S x.val.1).trans (congrArg H.unit (α.source x).symm)
  exact h.trans ((native_comp_congr H hi rfl _ (Operations.Laws.unit_target _)).trans
    (Operations.Laws.id_comp _))

@[simp] theorem comp_ident (α : Transformation G SG H S T) :
    comp G SG H SH S T T α (ident G SG H T) = α := by
  apply NaturalTransformation.ext
  funext x
  let z : CompositionCover G SG H S T T := ⟨(x,x.val.2),x.property⟩
  have h := comp_app G SG H SH S T T α (ident G SG H T) z
  have hi := (ident_diagonal G SG H T x.val.2).trans (congrArg H.unit (α.target x).symm)
  exact h.trans ((native_comp_congr H rfl hi _ (Operations.Laws.unit_source _).symm).trans
    (Operations.Laws.comp_id _))

theorem identityArrow_comp (x y z : S.Carrier) (hxy : S.cover x = S.cover y) (hyz : S.cover y = S.cover z) :
    (Pullback.operations G SG S.cover S.cover_etale).comp
      (identityArrow G SG H S ⟨(x,y),hxy⟩) (identityArrow G SG H S ⟨(y,z),hyz⟩) rfl =
    identityArrow G SG H S ⟨(x,z),hxy.trans hyz⟩ := by
  refine Pullback.arrow_ext G SG S.cover S.cover_etale ?_ ?_ ?_
  · rfl
  rotate_left
  · rfl
  change G.comp (G.unit (S.cover x)) (G.unit (S.cover y)) _ = G.unit (S.cover x)
  simpa only [Operations.Laws.unit_target,hxy] using Operations.Laws.comp_id (G := G) (G.unit (S.cover x))

theorem ident_pair_comp (x y z : S.Carrier) (hxy : S.cover x = S.cover y) (hyz : S.cover y = S.cover z) :
    H.comp ((ident G SG H S).app ⟨(x,y),hxy⟩) ((ident G SG H S).app ⟨(y,z),hyz⟩)
      (((ident G SG H S).target ⟨(x,y),hxy⟩).trans ((ident G SG H S).source ⟨(y,z),hyz⟩).symm) =
    (ident G SG H S).app ⟨(x,z),hxy.trans hyz⟩ :=
  (S.functor.composition (identityArrow G SG H S ⟨(x,y),hxy⟩)
    (identityArrow G SG H S ⟨(y,z),hyz⟩) rfl).symm.trans
      (congrArg S.functor.map (identityArrow_comp G SG H S x y z hxy hyz))

section Refinement
variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
  [IsManifold (modelWithCorners d) ∞ Y]
  (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
  (hqs : Function.Surjective q) (r : Y → S.Carrier)
  (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
  (comm : ∀ y, S.cover (r y) = q y)

def refinementForwardMap (z : Pullback.Common q hq S.cover S.cover_etale) : S.Common G SG H S :=
  ⟨(r z.val.1,z.val.2),(comm z.val.1).trans z.property⟩

def refinementBackwardMap (z : Pullback.Common S.cover S.cover_etale q hq) : S.Common G SG H S :=
  ⟨(z.val.1,r z.val.2),z.property.trans (comm z.val.2).symm⟩

include hr in
theorem refinementForwardMap_smooth : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞
    (refinementForwardMap G SG H S q hq r comm) :=
  modelLift_smooth S.cover_etale.contMDiff S.cover_etale
    (fun z : Pullback.Common q hq S.cover S.cover_etale => r z.val.1) (fun z => z.val.2) _
    (hr.comp (sheets hq.contMDiff S.cover_etale).smooth_proj)
    (model_second_smooth hq.contMDiff S.cover_etale).continuous

include hr in
theorem refinementBackwardMap_smooth : ContMDiff (modelWithCorners S.dimension) (modelWithCorners S.dimension) ∞
    (refinementBackwardMap G SG H S q hq r comm) :=
  modelLift_smooth S.cover_etale.contMDiff S.cover_etale
    (fun z : Pullback.Common S.cover S.cover_etale q hq => z.val.1) (fun z => r z.val.2) _
    (sheets S.cover_etale.contMDiff hq).smooth_proj
    (hr.comp (model_second_smooth S.cover_etale.contMDiff hq)).continuous

def refinementForwardFunctor := Pullback.refinementFunctor G SG
  (S.commonCover G SG H S) (S.commonCover_etale G SG H S)
  (Pullback.commonCover q hq S.cover S.cover_etale) (Pullback.commonCover_etale q hq S.cover S.cover_etale)
  (refinementForwardMap G SG H S q hq r comm) (refinementForwardMap_smooth G SG H S q hq r hr comm)
  (fun z => comm z.val.1)

def refinementBackwardFunctor := Pullback.refinementFunctor G SG
  (S.commonCover G SG H S) (S.commonCover_etale G SG H S)
  (Pullback.commonCover S.cover S.cover_etale q hq) (Pullback.commonCover_etale S.cover S.cover_etale q hq)
  (refinementBackwardMap G SG H S q hq r comm) (refinementBackwardMap_smooth G SG H S q hq r hr comm)
  (fun _ => rfl)

/-- A refinement has an actual smooth common-cover transformation to the original span. -/
def refinementToOriginal : Transformation G SG H (S.refine G SG H q hq hqs r hr comm) S :=
  NaturalTransformation.whiskerRight
    (NaturalTransformation.whiskerLeft (refinementForwardFunctor G SG H S q hq r hr comm)
      (identityChange G SG H S)) S.functor

/-- The reverse transformation reverses the two lifts of the unit-labelled arrow. -/
def originalToRefinement : Transformation G SG H S (S.refine G SG H q hq hqs r hr comm) :=
  NaturalTransformation.whiskerRight
    (NaturalTransformation.whiskerLeft (refinementBackwardFunctor G SG H S q hq r hr comm)
      (identityChange G SG H S)) S.functor

@[simp] theorem original_refinement_original :
    comp G SG H SH S (S.refine G SG H q hq hqs r hr comm) S
      (originalToRefinement G SG H S q hq hqs r hr comm)
      (refinementToOriginal G SG H S q hq hqs r hr comm) = ident G SG H S := by
  apply NaturalTransformation.ext
  funext x
  obtain ⟨y,hy⟩ := hqs (S.cover x.val.1)
  let z : CompositionCover G SG H S (S.refine G SG H q hq hqs r hr comm) S := ⟨(x,y),hy.symm⟩
  have h := comp_app G SG H SH S (S.refine G SG H q hq hqs r hr comm) S
    (originalToRefinement G SG H S q hq hqs r hr comm)
    (refinementToOriginal G SG H S q hq hqs r hr comm) z
  exact h.trans (ident_pair_comp G SG H S x.val.1 (r y) x.val.2
    ((comm y).trans hy).symm ((comm y).trans (hy.trans x.property)))

@[simp] theorem refinement_original_refinement :
    comp G SG H SH (S.refine G SG H q hq hqs r hr comm) S (S.refine G SG H q hq hqs r hr comm)
      (refinementToOriginal G SG H S q hq hqs r hr comm)
      (originalToRefinement G SG H S q hq hqs r hr comm) =
      ident G SG H (S.refine G SG H q hq hqs r hr comm) := by
  apply NaturalTransformation.ext
  funext x
  let z : CompositionCover G SG H (S.refine G SG H q hq hqs r hr comm) S
      (S.refine G SG H q hq hqs r hr comm) := ⟨(x,r x.val.1),(comm x.val.1).symm⟩
  have h := comp_app G SG H SH (S.refine G SG H q hq hqs r hr comm) S
    (S.refine G SG H q hq hqs r hr comm)
    (refinementToOriginal G SG H S q hq hqs r hr comm)
    (originalToRefinement G SG H S q hq hqs r hr comm) z
  have he := ident_pair_comp G SG H S (r x.val.1) (r x.val.1) (r x.val.2)
    rfl ((comm x.val.1).trans (x.property.trans (comm x.val.2).symm))
  apply Eq.trans (h.trans he)
  change S.functor.map _ = S.functor.map _
  apply congrArg S.functor.map
  refine Pullback.arrow_ext G SG S.cover S.cover_etale ?_ ?_ ?_
  · rfl
  · exact congrArg G.unit (comm x.val.1)
  · rfl

end Refinement

end Transformation
/-- The mapping category uses genuine smooth common-cover transformations. -/
@[instance_reducible] def mappingCategory : CategoryTheory.Category (Span (m := m) (n := n) G SG H) where
  Hom S T := Transformation G SG H S T
  id S := Transformation.ident G SG H S
  comp {S T U} α β := Transformation.comp G SG H SH S T U α β
  id_comp := fun α => Transformation.ident_comp G SG H SH _ _ α
  comp_id := fun α => Transformation.comp_ident G SG H SH _ _ α
  assoc := fun α β γ => Transformation.comp_assoc G SG H SH _ _ _ _ α β γ

/-- Refinement invariance is an isomorphism with derived common-cover components. -/
def Span.refinementIso {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
    [IsManifold (modelWithCorners d) ∞ Y]
    (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
    (hqs : Function.Surjective q) (r : Y → S.Carrier)
    (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
    (comm : ∀ y, S.cover (r y) = q y) :
    letI := mappingCategory G SG H SH
    S.refine G SG H q hq hqs r hr comm ≅ S := by
  letI := mappingCategory G SG H SH
  exact {
    hom := Transformation.refinementToOriginal G SG H S q hq hqs r hr comm
    inv := Transformation.originalToRefinement G SG H S q hq hqs r hr comm
    hom_inv_id := Transformation.refinement_original_refinement G SG H SH S q hq hqs r hr comm
    inv_hom_id := Transformation.original_refinement_original G SG H SH S q hq hqs r hr comm }

/-- Refinement recovers the entire outgoing mapping set, including arbitrary isotropy-valued maps. -/
def Span.refinementHomEquiv {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Space d) Y]
    [IsManifold (modelWithCorners d) ∞ Y]
    (q : Y → B) (hq : IsLocalDiffeomorph (modelWithCorners d) (modelWithCorners m) ∞ q)
    (hqs : Function.Surjective q) (r : Y → S.Carrier)
    (hr : ContMDiff (modelWithCorners d) (modelWithCorners S.dimension) ∞ r)
    (comm : ∀ y, S.cover (r y) = q y) :
    Transformation G SG H (S.refine G SG H q hq hqs r hr comm) T ≃ Transformation G SG H S T := by
  letI := mappingCategory G SG H SH
  exact Iso.homCongr (S.refinementIso G SG H SH q hq hqs r hr comm) (Iso.refl T)

end SquareKit.SmoothNativeAnafunctor

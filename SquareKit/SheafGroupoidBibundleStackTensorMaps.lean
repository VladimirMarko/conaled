import SquareKit.SheafGroupoidBibundleBicategory
import SquareKit.SheafGroupoidBibundleFunctorCoherence

/-! Tensor maps on arbitrary principal inputs and the chosen stack interpretation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bibundle.TensorMaps
open CategoryTheory Opposite Limits
open SquareKit.SheafGroupoid.Bundle
open SquareKit.SheafGroupoid.Bundle.BalancedProduct
open SquareKit.SheafGroupoid.Bundle.BalancedFactorization
open SquareKit.SheafGroupoid.Bundle.BalancedAction
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {H K : Operations J} [H.Laws] [K.Laws]
variable {X : Sheaf J (Type (max u v))} {P P' : Principal H X}
variable {Q Q' : Bibundle H K}
variable (f : Bundle.Map P P') (g : Q ⟶ Q')

def rawBoth : ordinarySource P Q.right ⟶ ordinarySource P' Q'.right :=
  (ordinary_pullback P' Q'.right).lift
    (ordinaryFirst P Q.right ≫ g.toMap.totalMap)
    (ordinarySecond P Q.right ≫ f.totalMap) (by
      apply Sheaf.hom_ext
      ext U z
      rcases z with ⟨⟨⟨x,h⟩,p⟩,⟨⟨⟨h',k⟩,q⟩,e⟩⟩
      change h' = h at e
      subst h'
      rfl)

theorem rawBoth_pair (x : X.obj.Elements) (m : H.Section x.obj)
    (p : Fiber H X P.family x m) (k : K.Section x.obj)
    (q : Fiber K H.objects Q.right.family (atSection m) k) :
    (rawBoth f g).hom.app x.obj (pairPoint P Q.right x m p k q) =
      pairPoint P' Q'.right x m (f.hom.app (point H X x m) p) k
        (g.hom.app (point K H.objects (atSection m) k) q) := by
  apply Types.ext_of_isPullback
    (SheafImage.sections_isPullback (ordinary_pullback P' Q'.right) x.obj)
  · exact congrArg (fun a : ordinarySource P Q.right ⟶ SquareKit.SheafGroupoid.Bundle.BalancedProduct.total Q'.right =>
      a.hom.app x.obj (pairPoint P Q.right x m p k q))
        ((ordinary_pullback P' Q'.right).lift_fst _ _ _)
  · exact congrArg (fun a : ordinarySource P Q.right ⟶ SquareKit.SheafGroupoid.Bundle.BalancedProduct.total P' =>
      a.hom.app x.obj (pairPoint P Q.right x m p k q))
        ((ordinary_pullback P' Q'.right).lift_snd _ _ _)

theorem rawBoth_balanced : IsBalanced P Q.right Q.left
    (rawBoth f g ≫ balancedMap P' Q'.right Q'.left) := by
  intro x m n h p k q
  change (balancedMap P' Q'.right Q'.left).hom.app x.obj
    ((rawBoth f g).hom.app x.obj _) =
    (balancedMap P' Q'.right Q'.left).hom.app x.obj ((rawBoth f g).hom.app x.obj _)
  rw [rawBoth_pair, rawBoth_pair, f.equivariant, g.left_equivariant]
  exact balancedMap_balancing P' Q'.right Q'.left x h _ k _

def mapTotal : SquareKit.SheafGroupoid.Bundle.BalancedProduct.total (compositionRightBundle P Q.right Q.left) ⟶ SquareKit.SheafGroupoid.Bundle.BalancedProduct.total (compositionRightBundle P' Q'.right Q'.left) :=
  balancedDesc P Q.right Q.left
    (rawBoth f g ≫ balancedMap P' Q'.right Q'.left) (rawBoth_balanced f g)

theorem mapTotal_fac : balancedMap P Q.right Q.left ≫ mapTotal f g =
    rawBoth f g ≫ balancedMap P' Q'.right Q'.left := balancedDesc_fac _ _ _ _ _

theorem mapTotal_projection : mapTotal f g ≫ SplitSheaf.p (compositionRightBundle P' Q'.right Q'.left).family =
    SplitSheaf.p (compositionRightBundle P Q.right Q.left).family := by
  apply (cancel_epi (balancedMap P Q.right Q.left)).mp
  rw [← Category.assoc, mapTotal_fac]
  apply Sheaf.hom_ext
  ext U z
  rcases z with ⟨⟨⟨x,h⟩,p⟩,⟨⟨⟨h',k⟩,q⟩,e⟩⟩
  change h' = h at e
  subst h'
  exact congrArg Sigma.fst ((congrArg ((balancedMap P' Q'.right Q'.left).hom.app U)
    (rawBoth_pair f g (X.obj.elementsMk U x) ⟨h⟩ p ⟨k⟩ q)).trans
      (balancedMap_pair P' Q'.right Q'.left (X.obj.elementsMk U x) ⟨h⟩ _ ⟨k⟩ _))

def mapFamily : (compositionRightBundle P Q.right Q.left).family.family ⟶ (compositionRightBundle P' Q'.right Q'.left).family.family :=
  SplitSheaf.mapOfTotal (mapTotal f g) (mapTotal_projection f g)

theorem mapFamily_fac : balancedMap P Q.right Q.left ≫ SplitSheaf.totalMap (mapFamily f g) =
    rawBoth f g ≫ balancedMap P' Q'.right Q'.left := by
  unfold mapFamily
  rw [SplitSheaf.totalMap_mapOfTotal, mapTotal_fac]

theorem mapFamily_tensorPoint (x : X.obj.Elements) (m : H.Section x.obj)
    (p : Fiber H X P.family x m) (k : K.Section x.obj)
    (q : Fiber K H.objects Q.right.family (atSection m) k) :
    (mapFamily f g).app (point K X x k)
      (tensorPoint P Q.right Q.left x m p k q) =
    tensorPoint P' Q'.right Q'.left x m (f.hom.app (point H X x m) p) k
      (g.hom.app (point K H.objects (atSection m) k) q) := by
  have he := congrArg (fun a : ordinarySource P Q.right ⟶ SquareKit.SheafGroupoid.Bundle.BalancedProduct.total (compositionRightBundle P' Q'.right Q'.left) =>
    a.hom.app x.obj (pairPoint P Q.right x m p k q)) (mapFamily_fac f g)
  have hp := (congrArg ((balancedMap P' Q'.right Q'.left).hom.app x.obj)
    (rawBoth_pair f g x m p k q)).trans
      (balancedMap_pair P' Q'.right Q'.left x m _ k _)
  exact eq_of_heq (Sigma.mk.inj_iff.mp (he.trans hp)).2

theorem mapFamily_equivariant (x : X.obj.Elements) {k l : K.Section x.obj}
    (a : k ⟶ l) (t : Fiber K X (compositionRightBundle P Q.right Q.left).family x l) :
    (mapFamily f g).app (point K X x k) ((compositionRightBundle P Q.right Q.left).act x a t) =
    (compositionRightBundle P' Q'.right Q'.left).act x a ((mapFamily f g).app (point K X x l) t) := by
  apply equivariant_of_local_points (cover P) (compositionRightBundle P Q.right Q.left).toAction
    (compositionRightBundle P' Q'.right Q'.left).toAction (mapFamily f g) ?_ x a t
  intro z b k l a t
  let m := coverAnchor P z b
  let p := coverPoint P z b
  let b' : (cover P).family.obj z := ⟨⟨(z.val,m.val),p⟩,rfl⟩
  let q := Descent.evaluationEquiv (compositionDatum P Q.right Q.left) z b' l t
  have ht : tensorPoint P Q.right Q.left z m p l q = t := Equiv.symm_apply_apply _ t
  change (mapFamily f g).app _ ((compositionRightBundle P Q.right Q.left).act z a t) = _
  rw [← ht, ← tensorPoint_equivariant, mapFamily_tensorPoint, mapFamily_tensorPoint,
    g.equivariant]
  exact tensorPoint_equivariant P' Q'.right Q'.left z m _ a _

/-- The induced map on the actual balanced object, with arbitrary principal source. -/
def map : Bundle.Map (compositionRightBundle P Q.right Q.left)
    (compositionRightBundle P' Q'.right Q'.left) where
  hom := mapFamily f g
  equivariant x _ _ a t := mapFamily_equivariant f g x a t

@[simp] theorem map_ident (P : Principal H X) (Q : Bibundle H K) :
    map (Bundle.Map.ident P) (𝟙 Q) = Bundle.Map.ident (compositionRightBundle P Q.right Q.left) := by
  apply tensor_bundle_map_ext Q
  intro x m p k q
  exact mapFamily_tensorPoint (Bundle.Map.ident P) (𝟙 Q) x m p k q

theorem map_comp {P'' : Principal H X} {Q'' : Bibundle H K}
    (f' : Bundle.Map P' P'') (g' : Q' ⟶ Q'') :
    map (f.comp f') (g ≫ g') = (map f g).comp (map f' g') := by
  apply tensor_bundle_map_ext Q
  intro x m p k q
  change (mapFamily (f.comp f') (g ≫ g')).app _ _ =
    (mapFamily f' g').app _ ((mapFamily f g).app _ _)
  rw [mapFamily_tensorPoint, mapFamily_tensorPoint, mapFamily_tensorPoint]
  rfl

/-- With an identity second map, the construction is the established tensor map. -/
theorem map_right_ident (Q : Bibundle H K) : map f (𝟙 Q) = tensorMap Q.right Q.left f := by
  apply tensor_bundle_map_ext Q
  intro x m p k q
  exact (mapFamily_tensorPoint f (𝟙 Q) x m p k q).trans
    (tensorMapFamily_tensorPoint Q.right Q.left f x m p k q).symm

/-- On bibundles, the arbitrary-input construction recovers the existing balanced map. -/
theorem map_bibundle {G : Operations J} [G.Laws] {R R' : Bibundle G H} (f : R ⟶ R') :
    map f.toMap g = (Bibundle.map f g).toMap := by
  apply tensor_bundle_map_ext Q
  intro x m p k q
  exact (mapFamily_tensorPoint f.toMap g x m p k q).trans
    (Bibundle.mapFamily_tensorPoint f g x m p k q).symm

/-- Base change commutes with both maps on the actual quotient. -/
theorem map_baseChange {Y : Sheaf J (Type (max u v))} (r : Y ⟶ X) :
    (map (f.reindex r) g).comp (baseChangeMap P' Q'.right Q'.left r) =
      (baseChangeMap P Q.right Q.left r).comp ((map f g).reindex r) := by
  apply tensor_bundle_map_ext Q
  intro y m p k q
  change (baseChangeFamily P' Q'.right Q'.left r).app _ ((mapFamily (f.reindex r) g).app _ _) =
    (mapFamily f g).app _ ((baseChangeFamily P Q.right Q.left r).app _ _)
  rw [mapFamily_tensorPoint, baseChangeFamily_tensorPoint, baseChangeFamily_tensorPoint]
  exact (mapFamily_tensorPoint f g (r.hom.mapElements.obj y) m p k q).symm

/-- The actual tensor map in the second factor is natural in every principal input. -/
def tensorNatTrans : tensorComponent (X := X) Q ⟶ tensorComponent (X := X) Q' where
  app P := map (Bundle.Map.ident P) g
  naturality {P P'} f := by
    apply tensor_bundle_map_ext Q
    intro x m p k q
    change (mapFamily (Bundle.Map.ident P') g).app _ ((tensorMapFamily Q.right Q.left f).app _ _) =
      (tensorMapFamily Q'.right Q'.left f).app _ ((mapFamily (Bundle.Map.ident P) g).app _ _)
    rw [tensorMapFamily_tensorPoint, mapFamily_tensorPoint,
      mapFamily_tensorPoint, tensorMapFamily_tensorPoint]
    rfl

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Tensoring a bibundle map gives its actual all-stage modification. -/
def tensorModification : tensorTransformation Q ⟶ tensorTransformation Q' where
  as.app Y := Cat.Hom₂.ofNatTrans (tensorNatTrans (X := Y.as.unop) g)
  as.naturality r := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext P
    exact map_baseChange (Bundle.Map.ident P) g r.as.unop

@[simp] theorem tensorModification_ident (Q : Bibundle H K) :
    tensorModification (𝟙 Q) = 𝟙 (tensorTransformation Q) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  exact map_ident P Q

theorem tensorModification_comp {Q'' : Bibundle H K} (g' : Q' ⟶ Q'') :
    tensorModification (g ≫ g') = tensorModification g ≫ tensorModification g' := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext P
  exact map_comp (Bundle.Map.ident P) g (Bundle.Map.ident P) g'

/-- The tensor interpretation acts functorially through the actual pointwise quotient maps. -/
def tensorAssignment : Bibundle H K ⥤ (pseudofunctor H ⟶ pseudofunctor K) where
  obj := tensorTransformation
  map := tensorModification
  map_id := tensorModification_ident
  map_comp f g := tensorModification_comp f g

variable {G : Operations J} [G.Laws]

/-- Reconstruction respects the actual second-factor modification on representatives. -/
theorem reconstructedTensorIso_second_naturality
    (θ : G.pseudofunctor ⟶ pseudofunctor H) :
    recoveredModification (Bicategory.whiskerLeft θ (tensorModification g)) ≫ (reconstructedTensorIso Q' θ).hom =
      (reconstructedTensorIso Q θ).hom ≫ Bibundle.map (𝟙 (recoveredBibundle θ)) g := by
  apply Bibundle.Map.ext
  change Bundle.Map.comp _ (reconstructedTensorIso Q' θ).hom.toMap =
    Bundle.Map.comp (reconstructedTensorIso Q θ).hom.toMap _
  rw [reconstructedTensorIso_toMap, reconstructedTensorIso_toMap]
  exact map_bibundle g (𝟙 (recoveredBibundle θ))

/-- The existing bibundle bicategory supplies tensoring on the left. -/
def tensorLeftFunctor (P : Bibundle G H) : Bibundle H K ⥤ Bibundle G K :=
  Bicategory.precomp (⟨K, inferInstance⟩ : SheafGroupoid J)
    (show (⟨G, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨H, inferInstance⟩ from P)

/-- An actual first-factor isomorphism gives the natural tensor comparison. -/
def tensorLeftFunctorIso {P P' : Bibundle G H} (i : P ≅ P') :
    tensorLeftFunctor (K := K) P ≅ tensorLeftFunctor P' :=
  (Bicategory.precomposing (⟨G, inferInstance⟩ : SheafGroupoid J)
    ⟨H, inferInstance⟩ ⟨K, inferInstance⟩).mapIso i

/-- Tensor reconstruction is also natural in the actual second factor. -/
def reconstructedTensorSecondNatIso (θ : G.pseudofunctor ⟶ pseudofunctor H) :
    (tensorAssignment ⋙ Bicategory.precomp (pseudofunctor K) θ) ⋙ reconstruction ≅
      tensorLeftFunctor (recoveredBibundle θ) :=
  NatIso.ofComponents (fun Q => reconstructedTensorIso Q θ)
    (fun g => reconstructedTensorIso_second_naturality g θ)

/-- Source comparison in the second factor uses the actual pointwise tensor modification. -/
def tensorSourceSecondNatIso (P : Bibundle G H) :
    tensorAssignment ⋙ Bicategory.precomp (pseudofunctor K) (sourceTransformation P) ≅
      tensorLeftFunctor P ⋙ sourceAssignment :=
  CategoryTheory.Functor.isoWhiskerLeft
      (tensorAssignment ⋙ Bicategory.precomp (pseudofunctor K) (sourceTransformation P)) sourceCounitIso.symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (reconstructedTensorSecondNatIso (sourceTransformation P)) sourceAssignment ≪≫
    CategoryTheory.Functor.isoWhiskerRight (tensorLeftFunctorIso (sourceUnitIso.app P).symm) sourceAssignment

@[simp] theorem tensorSourceSecondNatIso_app (P : Bibundle G H) (Q : Bibundle H K) :
    (tensorSourceSecondNatIso P).app Q = tensorSourceComparison P Q := by
  apply Iso.ext
  rfl

/-- Recovery of the explicit tensor modification is natural on all bibundle maps. -/
def actualTensorRecoveryNatIso :
    tensorAssignment (H := H) (K := K) ⋙ Bicategory.precomp (pseudofunctor K) (unit H) ≅
      sourceAssignment :=
  tensorSourceSecondNatIso (Bibundle.identity H) ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (Bicategory.leftUnitorNatIso (⟨H, inferInstance⟩ : SheafGroupoid J) ⟨K, inferInstance⟩) sourceAssignment

@[simp] theorem actualTensorRecoveryNatIso_app (Q : Bibundle H K) :
    (actualTensorRecoveryNatIso (H := H) (K := K)).app Q = tensorRecovery Q := by
  apply Iso.ext
  change ((tensorSourceSecondNatIso (Bibundle.identity H)).app Q).hom ≫
      sourceAssignment.map (Bibundle.leftUnitor Q).hom = _
  rw [tensorSourceSecondNatIso_app]
  change _ = Bicategory.whiskerRight (𝟙 (unit H)) (tensorTransformation Q) ≫
    (tensorSourceComparison (Bibundle.identity H) Q).hom ≫ sourceAssignment.map (Bibundle.leftUnitor Q).hom
  rw [Bicategory.id_whiskerRight, Category.id_comp]

/-- The existing stack assignment acts by the actual balanced maps at every stage. -/
theorem tensorModification_eq_concrete : tensorModification g = concreteStackAssignment.map g := by
  apply (universalEquivalence H (pseudofunctor K)).fullyFaithfulFunctor.map_injective
  apply (cancel_mono (tensorRecovery Q').hom).1
  have h₁ := (actualTensorRecoveryNatIso (H := H) (K := K)).hom.naturality g
  have h₂ := (tensorRecoveryNatIso (G := H) (H := K)).hom.naturality g
  change Bicategory.whiskerLeft (unit H) (tensorModification g) ≫
      (actualTensorRecoveryNatIso.app Q').hom = (actualTensorRecoveryNatIso.app Q).hom ≫
        sourceAssignment.map g at h₁
  change Bicategory.whiskerLeft (unit H) (concreteStackAssignment.map g) ≫
      (tensorRecoveryNatIso.app Q').hom = (tensorRecoveryNatIso.app Q).hom ≫
        sourceAssignment.map g at h₂
  rw [actualTensorRecoveryNatIso_app, actualTensorRecoveryNatIso_app] at h₁
  rw [tensorRecoveryNatIso_app, tensorRecoveryNatIso_app] at h₂
  exact h₁.trans h₂.symm

open Bicategory

/-- The second-factor compositor comparison before fully faithful cancellation. -/
def tensorStackCompRestrictedRight (P : Bibundle G H) :
    (tensorAssignment (H := H) (K := K) ⋙ precomp (pseudofunctor K) (tensorTransformation P)) ⋙
      precomp (pseudofunctor K) (unit G) ≅
    tensorLeftFunctor P ⋙ (tensorAssignment ⋙ precomp (pseudofunctor K) (unit G)) :=
  CategoryTheory.Functor.isoWhiskerLeft tensorAssignment
      (associatorNatIsoRight (unit G) (tensorTransformation P) (pseudofunctor K)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft tensorAssignment
      ((precomposing G.pseudofunctor (pseudofunctor H) (pseudofunctor K)).mapIso (tensorRecovery P)) ≪≫
    tensorSourceSecondNatIso P ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (tensorLeftFunctor P) actualTensorRecoveryNatIso.symm

theorem tensorStackComp_restriction_right (P : Bibundle G H) (Q : Bibundle H K) :
    (precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q).hom =
      ((tensorStackCompRestrictedRight P).app Q).hom := by
  rw [show (precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q).hom =
      (α_ (unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
        whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
          (tensorSourceComparison P Q).hom ≫ (tensorRecovery (tensor P Q)).inv from
    (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_preimage _]
  change _ = (α_ (unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
    whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
      ((tensorSourceSecondNatIso P).app Q).hom ≫ (actualTensorRecoveryNatIso.app (tensor P Q)).inv
  rw [tensorSourceSecondNatIso_app, actualTensorRecoveryNatIso_app]

/-- The actual chosen compositor is natural in all maps of the second tensor factor. -/
theorem tensorStackComp_right_naturality (P : Bibundle G H) :
    whiskerLeft (tensorTransformation P) (concreteStackAssignment.map g) ≫ (tensorStackComp P Q').hom =
      (tensorStackComp P Q).hom ≫ concreteStackAssignment.map (Bibundle.map (𝟙 P) g) := by
  rw [← tensorModification_eq_concrete g, ← tensorModification_eq_concrete (Bibundle.map (𝟙 P) g)]
  apply (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_injective
  simp only [CategoryTheory.Functor.map_comp]
  change (precomp (pseudofunctor K) (unit G)).map _ ≫
      (precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q').hom =
    (precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q).hom ≫
      (precomp (pseudofunctor K) (unit G)).map _
  rw [tensorStackComp_restriction_right, tensorStackComp_restriction_right]
  exact (tensorStackCompRestrictedRight P).hom.naturality g

end SquareKit.SheafGroupoid.Bibundle.TensorMaps

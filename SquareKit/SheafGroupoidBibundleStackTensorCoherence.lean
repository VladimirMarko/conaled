import SquareKit.SheafGroupoidPrincipalBibundle
import SquareKit.SheafGroupoidBibundleStackTensorMaps

/-! Coherence of tensor interpretation through arbitrary principal-bundle parameters. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bibundle.TensorCoherence
open CategoryTheory Opposite
open SquareKit.SheafGroupoid.Bundle
open SquareKit.SheafGroupoid.Bundle.BalancedFactorization
open SquareKit.SheafGroupoid.Bundle.BalancedAction
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G H K : Operations J} [G.Laws] [H.Laws] [K.Laws]
variable {X : Sheaf J (Type (max u v))}

/-- The actual balanced associator on every principal input, inherited through its discrete base. -/
def associator (T : Principal G X) (P : Bibundle G H) (Q : Bibundle H K) :
    compositionRightBundle (compositionRightBundle T P.right P.left) Q.right Q.left ≅
      compositionRightBundle T (tensor P Q).right (tensor P Q).left :=
  (Discrete.forget X).mapIso (Bibundle.associator (Discrete.ofPrincipal X T) P Q)

/-- The actual tensor unit on every principal input. -/
def rightUnitor (T : Principal G X) :
    compositionRightBundle T (Bibundle.identity G).right (Bibundle.identity G).left ≅ T :=
  (Discrete.forget X).mapIso (Bibundle.rightUnitor (Discrete.ofPrincipal X T))

/-- Associativity retains the supplied representatives at arbitrary stages. -/
theorem associator_tensorPoint (T : Principal G X) (P : Bibundle G H) (Q : Bibundle H K)
    (x : X.obj.Elements) (g : G.Section x.obj) (t : Fiber G X T.family x g)
    (h : H.Section x.obj) (p : Fiber H G.objects P.right.family (atSection g) h)
    (k : K.Section x.obj) (q : Fiber K H.objects Q.right.family (atSection h) k) :
    (associator T P Q).hom.hom.app (point K X x k)
      (tensorPoint (compositionRightBundle T P.right P.left) Q.right Q.left x h
        (tensorPoint T P.right P.left x g t h p) k q) =
      tensorPoint T (tensor P Q).right (tensor P Q).left x g t k
        (tensorPoint P.right Q.right Q.left (atSection g) h p k q) :=
  Bibundle.associator_tensorPoint (Discrete.ofPrincipal X T) P Q x g t h p k q

/-- The existing first-factor bibundle map is the arbitrary-principal tensor map. -/
theorem map_right_toMap {R R' : Bibundle G H} (f : R ⟶ R') (Q : Bibundle H K) :
    (Bibundle.map f (𝟙 Q)).toMap = tensorMap Q.right Q.left f.toMap :=
  (TensorMaps.map_bibundle (𝟙 Q) f).symm.trans (TensorMaps.map_right_ident f.toMap Q)

/-- The reused associator is natural on every principal-bundle morphism. -/
theorem associator_naturality {T T' : Principal G X} (f : Bundle.Map T T')
    (P : Bibundle G H) (Q : Bibundle H K) :
    (tensorMap Q.right Q.left (tensorMap P.right P.left f)).comp (associator T' P Q).hom =
      (associator T P Q).hom.comp (tensorMap (tensor P Q).right (tensor P Q).left f) := by
  have h := Bibundle.associator_natural (Discrete.ofPrincipalMap X f) (𝟙 P) (𝟙 Q)
  have hi : Bibundle.map (𝟙 P) (𝟙 Q) = 𝟙 (tensor P Q) := Bibundle.map_id P Q
  rw [hi] at h
  have hh := congrArg Bibundle.Map.toMap h
  change Bundle.Map.comp (Bibundle.map (Bibundle.map (Discrete.ofPrincipalMap X f) (𝟙 P)) (𝟙 Q)).toMap
      (associator T' P Q).hom =
    Bundle.Map.comp (associator T P Q).hom (Bibundle.map (Discrete.ofPrincipalMap X f) (𝟙 (tensor P Q))).toMap at hh
  rw [map_right_toMap, map_right_toMap, map_right_toMap] at hh
  exact hh

/-- The reused tensor unit is natural on all principal-bundle maps. -/
theorem rightUnitor_naturality {T T' : Principal G X} (f : Bundle.Map T T') :
    (tensorMap (Bibundle.identity G).right (Bibundle.identity G).left f).comp (rightUnitor T').hom =
      (rightUnitor T).hom.comp f := by
  have h := congrArg Bibundle.Map.toMap (Bibundle.rightUnitor_natural (Discrete.ofPrincipalMap X f))
  change Bundle.Map.comp (Bibundle.map (Discrete.ofPrincipalMap X f) (𝟙 (Bibundle.identity G))).toMap
      (rightUnitor T').hom = Bundle.Map.comp (rightUnitor T).hom f at h
  rw [map_right_toMap] at h
  exact h

/-- The tensor-composition comparison on the full category of principal inputs. -/
def componentCompIso (P : Bibundle G H) (Q : Bibundle H K) :
    tensorComponent (X := X) P ⋙ tensorComponent Q ≅ tensorComponent (tensor P Q) :=
  NatIso.ofComponents (fun T => associator T P Q) (fun f => associator_naturality f P Q)

/-- The tensor-unit comparison on the same full category. -/
def componentUnitIso : tensorComponent (X := X) (Bibundle.identity G) ≅ 𝟭 (Principal G X) :=
  NatIso.ofComponents rightUnitor (fun f => rightUnitor_naturality f)

/-- Triple representatives detect every map out of the arbitrary-principal tensor. -/
theorem triple_map_ext (T : Principal G X) (P : Bibundle G H) (Q : Bibundle H K)
    {R : Principal K X}
    (a b : Bundle.Map (compositionRightBundle (compositionRightBundle T P.right P.left) Q.right Q.left) R)
    (h : ∀ (x : X.obj.Elements) (g : G.Section x.obj) (t : Fiber G X T.family x g)
      (h : H.Section x.obj) (p : Fiber H G.objects P.right.family (atSection g) h)
      (k : K.Section x.obj) (q : Fiber K H.objects Q.right.family (atSection h) k),
      a.hom.app (point K X x k) (tensorPoint (compositionRightBundle T P.right P.left) Q.right Q.left x h
        (tensorPoint T P.right P.left x g t h p) k q) =
      b.hom.app (point K X x k) (tensorPoint (compositionRightBundle T P.right P.left) Q.right Q.left x h
        (tensorPoint T P.right P.left x g t h p) k q)) : a = b := by
  have e := Bibundle.triple_map_ext (Discrete.ofPrincipal X T) P Q
    (Discrete.liftMap X (P := tensor (tensor (Discrete.ofPrincipal X T) P) Q) a)
    (Discrete.liftMap X (P := tensor (tensor (Discrete.ofPrincipal X T) P) Q) b) h
  exact congrArg Bibundle.Map.toMap e

/-- The actual associator commutes with arbitrary change of sheaf parameter. -/
theorem associator_baseChange (T : Principal G X) (P : Bibundle G H) (Q : Bibundle H K)
    {Y : Sheaf J (Type (max u v))} (r : Y ⟶ X) :
    (associator (Bundle.reindex T r) P Q).hom.comp
        (baseChangeMap T (tensor P Q).right (tensor P Q).left r) =
      ((tensorMap Q.right Q.left (baseChangeMap T P.right P.left r)).comp
        (baseChangeMap (compositionRightBundle T P.right P.left) Q.right Q.left r)).comp
          ((associator T P Q).hom.reindex r) := by
  apply triple_map_ext (Bundle.reindex T r) P Q
  intro y g t h p k q
  change (baseChangeFamily T (tensor P Q).right (tensor P Q).left r).app _
      ((associator (Bundle.reindex T r) P Q).hom.hom.app _ _) =
    (associator T P Q).hom.hom.app _
      ((baseChangeFamily (compositionRightBundle T P.right P.left) Q.right Q.left r).app _
        ((tensorMapFamily Q.right Q.left (baseChangeMap T P.right P.left r)).app _ _))
  rw [associator_tensorPoint, baseChangeFamily_tensorPoint,
    tensorMapFamily_tensorPoint, baseChangeFamily_tensorPoint]
  have hi := baseChangeFamily_tensorPoint T P.right P.left r y g t h p
  exact (associator_tensorPoint T P Q (r.hom.mapElements.obj y) g t h p k q).symm.trans
    (congrArg (fun z : Fiber H X (compositionRightBundle T P.right P.left).family
      (r.hom.mapElements.obj y) h => (associator T P Q).hom.hom.app
        (point K X (r.hom.mapElements.obj y) k)
        (tensorPoint (compositionRightBundle T P.right P.left) Q.right Q.left
          (r.hom.mapElements.obj y) h z k q)) hi.symm)

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The balanced associator gives the full all-stage tensor-composition modification. -/
def actualCompIso (P : Bibundle G H) (Q : Bibundle H K) :
    tensorTransformation P ≫ tensorTransformation Q ≅ tensorTransformation (tensor P Q) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun Y => Cat.Hom.isoMk (componentCompIso (X := Y.as.unop) P Q)) (by
      intro Y Z r
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext T
      exact associator_baseChange T P Q r.as.unop)

/-- The inverse unitor commutes with every parameter map, on actual identity-arrow representatives. -/
theorem rightUnitor_inv_baseChange (T : Principal G X)
    {Y : Sheaf J (Type (max u v))} (r : Y ⟶ X) :
    (rightUnitor (Bundle.reindex T r)).inv.comp
      (baseChangeMap T (Bibundle.identity G).right (Bibundle.identity G).left r) =
        (rightUnitor T).inv.reindex r := by
  apply Bundle.Map.ext
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro t
  rcases z with @⟨U, ⟨y, g⟩⟩
  let y' := Y.obj.elementsMk U y
  let g' : G.Section U := ⟨g⟩
  have h₁ := Bibundle.rightUnitFamily_pair (Discrete.ofPrincipal Y (Bundle.reindex T r)) y' g' t
  have h₂ := baseChangeFamily_tensorPoint T (Bibundle.identity G).right (Bibundle.identity G).left
    r y' g' t g' (identityPoint g')
  have h₃ := Bibundle.rightUnitFamily_pair (Discrete.ofPrincipal X T) (r.hom.mapElements.obj y') g' t
  exact (congrArg ((baseChangeFamily T (Bibundle.identity G).right (Bibundle.identity G).left r).app
    (point G Y y' g')) h₁).trans (h₂.trans h₃.symm)

/-- The forward unitor has the same base-change compatibility. -/
theorem rightUnitor_baseChange (T : Principal G X)
    {Y : Sheaf J (Type (max u v))} (r : Y ⟶ X) :
    (rightUnitor (Bundle.reindex T r)).hom =
      (baseChangeMap T (Bibundle.identity G).right (Bibundle.identity G).left r).comp
        ((rightUnitor T).hom.reindex r) := by
  apply (cancel_epi (rightUnitor (Bundle.reindex T r)).inv).1
  change (rightUnitor (Bundle.reindex T r)).inv ≫ (rightUnitor (Bundle.reindex T r)).hom =
    (rightUnitor (Bundle.reindex T r)).inv ≫ _ ≫ _
  rw [Iso.inv_hom_id, ← Category.assoc]
  change Bundle.Map.ident (Bundle.reindex T r) = ((rightUnitor (Bundle.reindex T r)).inv.comp
    (baseChangeMap T (Bibundle.identity G).right (Bibundle.identity G).left r)).comp
      ((rightUnitor T).hom.reindex r)
  rw [rightUnitor_inv_baseChange]
  exact ((Bundle.restriction r).map_comp (rightUnitor T).inv (rightUnitor T).hom).symm.trans
    (by rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl) |>.symm

/-- The actual balanced unitor is an all-stage invertible modification. -/
def actualUnitIso : tensorTransformation (Bibundle.identity G) ≅ 𝟙 (pseudofunctor G) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun Y => Cat.Hom.isoMk (componentUnitIso (G := G) (X := Y.as.unop))) (by
      intro Y Z r
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext T
      exact rightUnitor_baseChange T r.as.unop)

private theorem sourceUnitIso_inv_toMap (P : Bibundle G H) :
    (sourceUnitIso.app P).inv.toMap = Bundle.Map.ident P.right := by
  have h := congrArg Bibundle.Map.toMap (sourceUnitIso.app P).inv_hom_id
  exact h

private theorem sourceTensorIso_toMap (P : Bibundle G H) (Q : Bibundle H K) :
    ((reconstructedTensorIso Q (sourceTransformation P) ≪≫
      tensorIso (sourceUnitIso.app P).symm (Iso.refl Q)).hom).toMap =
      Bundle.Map.ident (compositionRightBundle P.right Q.right Q.left) := by
  change Bundle.Map.comp (reconstructedTensorIso Q (sourceTransformation P)).hom.toMap
    (Bibundle.map (sourceUnitIso.app P).inv (𝟙 Q)).toMap = _
  rw [reconstructedTensorIso_toMap, map_right_toMap, sourceUnitIso_inv_toMap]
  exact (tensorComponent Q).map_id P.right

/-- The chosen source-tensor comparison is the actual base-change map at every object. -/
theorem tensorSourceComparison_component (P : Bibundle G H) (Q : Bibundle H K) (x : G.Object X) :
    ((tensorSourceComparison P Q).hom.as.app (.mk (op X))).toNatTrans.app x =
      baseChangeMap P.right Q.right Q.left x.map := by
  change (SquareKit.StackDescentTransformation.comparison
      (sourceTransformation P ≫ tensorTransformation Q) x.map).hom.app (identityObject G) ≫
    (((reconstructedTensorIso Q (sourceTransformation P) ≪≫
      tensorIso (sourceUnitIso.app P).symm (Iso.refl Q)).hom).toMap.reindex x.map) = _
  rw [sourceTensorIso_toMap]
  change (SquareKit.StackDescentTransformation.comparison
    (sourceTransformation P ≫ tensorTransformation Q) x.map).hom.app (identityObject G) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine (SquareKit.StackDescentTransformation.comparison_vcomp_hom
    (sourceTransformation P) (tensorTransformation Q) x.map (identityObject G)).trans ?_
  change (tensorComponent Q).map (𝟙 (Bundle.reindex P.right x.map)) ≫
    baseChangeMap P.right Q.right Q.left x.map = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem tensorRecovery_hom (P : Bibundle G H) :
    (tensorRecovery P).hom = (tensorSourceComparison (Bibundle.identity G) P).hom ≫
      sourceAssignment.map (Bibundle.leftUnitor P).hom := by
  change Bicategory.whiskerRight (𝟙 (unit G)) (tensorTransformation P) ≫ _ ≫ _ = _
  rw [Bicategory.id_whiskerRight, Category.id_comp]
  rfl

/-- The chosen recovery map is base change followed by the actual left unitor. -/
theorem tensorRecovery_component (P : Bibundle G H) (x : G.Object X) :
    ((tensorRecovery P).hom.as.app (.mk (op X))).toNatTrans.app x =
      (baseChangeMap (Bibundle.identity G).right P.right P.left x.map).comp
        ((Bibundle.leftUnitor P).hom.toMap.reindex x.map) := by
  rw [tensorRecovery_hom]
  change Bundle.Map.comp
    (((tensorSourceComparison (Bibundle.identity G) P).hom.as.app (.mk (op X))).toNatTrans.app x) _ = _
  rw [tensorSourceComparison_component]
  rfl

private def rightBundleFunctor : Bibundle G H ⥤ Principal H G.objects where
  obj P := P.right
  map f := f.toMap
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem rightUnitor_toMap (P : Bibundle G H) :
    (rightUnitor P.right).hom = (Bibundle.rightUnitor P).hom.toMap := by
  have h : rightUnitor P.right = rightBundleFunctor.mapIso (Bibundle.rightUnitor P) := by
    apply Iso.ext_inv
    rfl
  exact congrArg Iso.hom h

/-- The explicit all-stage unitor is exactly the existing chosen tensor-stack unit. -/
theorem actualUnitIso_eq_tensorStackUnit : actualUnitIso (G := G) = tensorStackUnit := by
  apply Iso.ext
  apply (universalEquivalence G (pseudofunctor G)).fullyFaithfulFunctor.map_injective
  change (Bicategory.precomp (pseudofunctor G) (unit G)).map actualUnitIso.hom =
    (Bicategory.precomp (pseudofunctor G) (unit G)).map tensorStackUnit.hom
  rw [show (Bicategory.precomp (pseudofunctor G) (unit G)).map tensorStackUnit.hom =
      (tensorRecovery (Bibundle.identity G)).hom ≫
        (eqToIso sourceTransformation_identity).hom ≫ (Bicategory.rightUnitor (unit G)).inv from
    (universalEquivalence G (pseudofunctor G)).fullyFaithfulFunctor.map_preimage _]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (rightUnitor (regular G x)).hom =
    ((tensorRecovery (Bibundle.identity G)).hom.as.app Y).toNatTrans.app x
  rw [tensorRecovery_component]
  have hu : (Bibundle.leftUnitor (Bibundle.identity G)).hom =
      (Bibundle.rightUnitor (Bibundle.identity G)).hom :=
    Bicategory.unitors_equal (a := (⟨G, inferInstance⟩ : SheafGroupoid J))
  rw [hu]
  have h := rightUnitor_baseChange (Bibundle.identity G).right x.map
  rw [rightUnitor_toMap (Bibundle.identity G)] at h
  exact h

private theorem associator_toMap {L : Operations J} [L.Laws]
    (P : Bibundle G H) (Q : Bibundle H K) (R : Bibundle K L) :
    (associator P.right Q R).hom = (Bibundle.associator P Q R).hom.toMap := by
  have h : associator P.right Q R = rightBundleFunctor.mapIso (Bibundle.associator P Q R) := by
    apply Iso.ext_inv
    rfl
  exact congrArg Iso.hom h

private theorem leftUnitor_assoc_boundary {B : Type*} [Bicategory B]
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (Bicategory.associator (𝟙 a) f g).hom ≫ (Bicategory.leftUnitor (f ≫ g)).hom =
      Bicategory.whiskerRight (Bicategory.leftUnitor f).hom g := by
  bicategory

private theorem leftUnitor_assoc_toMap (P : Bibundle G H) (Q : Bibundle H K) :
    (associator (Bibundle.identity G).right P Q).hom.comp (Bibundle.leftUnitor (tensor P Q)).hom.toMap =
      tensorMap Q.right Q.left (Bibundle.leftUnitor P).hom.toMap := by
  have h : (Bibundle.associator (Bibundle.identity G) P Q).hom ≫
      (Bibundle.leftUnitor (tensor P Q)).hom = Bibundle.map (Bibundle.leftUnitor P).hom (𝟙 Q) :=
    leftUnitor_assoc_boundary
      (show (⟨G, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨H, inferInstance⟩ from P)
      (show (⟨H, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨K, inferInstance⟩ from Q)
  have hh := congrArg Bibundle.Map.toMap h
  change Bundle.Map.comp (Bibundle.associator (Bibundle.identity G) P Q).hom.toMap
    (Bibundle.leftUnitor (tensor P Q)).hom.toMap = (Bibundle.map (Bibundle.leftUnitor P).hom (𝟙 Q)).toMap at hh
  rw [← associator_toMap (Bibundle.identity G) P Q, map_right_toMap] at hh
  exact hh

/-- The actual associator has the exact recovery boundary used to choose the compositor. -/
theorem comp_recovery_boundary (P : Bibundle G H) (Q : Bibundle H K) (x : G.Object X) :
    (associator (regular G x) P Q).hom.comp
        (((tensorRecovery (tensor P Q)).hom.as.app (.mk (op X))).toNatTrans.app x) =
      (tensorMap Q.right Q.left
        (((tensorRecovery P).hom.as.app (.mk (op X))).toNatTrans.app x)).comp
          (baseChangeMap P.right Q.right Q.left x.map) := by
  rw [tensorRecovery_component (tensor P Q) x, tensorRecovery_component P x]
  have ha : (associator (regular G x) P Q).hom ≫
      baseChangeMap (Bibundle.identity G).right (tensor P Q).right (tensor P Q).left x.map =
    tensorMap Q.right Q.left (baseChangeMap (Bibundle.identity G).right P.right P.left x.map) ≫
      baseChangeMap (compositionRightBundle (Bibundle.identity G).right P.right P.left) Q.right Q.left x.map ≫
        (associator (Bibundle.identity G).right P Q).hom.reindex x.map :=
    associator_baseChange (Bibundle.identity G).right P Q x.map
  have hl := congrArg (fun f => f.reindex x.map) (leftUnitor_assoc_toMap P Q)
  change Bundle.Map.comp ((associator (Bibundle.identity G).right P Q).hom.reindex x.map)
      ((Bibundle.leftUnitor (tensor P Q)).hom.toMap.reindex x.map) =
    (tensorMap Q.right Q.left (Bibundle.leftUnitor P).hom.toMap).reindex x.map at hl
  have hn := (tensorBaseChange Q x.map).hom.naturality (Bibundle.leftUnitor P).hom.toMap
  change Bundle.Map.comp (tensorMap Q.right Q.left ((Bibundle.leftUnitor P).hom.toMap.reindex x.map))
      (baseChangeMap P.right Q.right Q.left x.map) =
    Bundle.Map.comp (baseChangeMap (compositionRightBundle (Bibundle.identity G).right P.right P.left) Q.right Q.left x.map)
      ((tensorMap Q.right Q.left (Bibundle.leftUnitor P).hom.toMap).reindex x.map) at hn
  change (associator (regular G x) P Q).hom ≫
      baseChangeMap (Bibundle.identity G).right (tensor P Q).right (tensor P Q).left x.map ≫
        (Bibundle.leftUnitor (tensor P Q)).hom.toMap.reindex x.map =
    (tensorComponent Q).map
      (baseChangeMap (Bibundle.identity G).right P.right P.left x.map ≫
        (Bibundle.leftUnitor P).hom.toMap.reindex x.map) ≫ baseChangeMap P.right Q.right Q.left x.map
  rw [← Category.assoc, ha]
  simp only [Category.assoc]
  have h₁ := congrArg (fun z =>
    (tensorMap Q.right Q.left (baseChangeMap (Bibundle.identity G).right P.right P.left x.map)).comp
      ((baseChangeMap (compositionRightBundle (Bibundle.identity G).right P.right P.left)
        Q.right Q.left x.map).comp z)) hl
  have h₂ := congrArg (fun z =>
    (tensorMap Q.right Q.left (baseChangeMap (Bibundle.identity G).right P.right P.left x.map)).comp z) hn.symm
  have h₃ := congrArg (fun z => Bundle.Map.comp z (baseChangeMap P.right Q.right Q.left x.map))
    ((tensorComponent Q).map_comp
      (baseChangeMap (Bibundle.identity G).right P.right P.left x.map)
      ((Bibundle.leftUnitor P).hom.toMap.reindex x.map)).symm
  exact h₁.trans (h₂.trans h₃)

private theorem tensorStackComp_recovery (P : Bibundle G H) (Q : Bibundle H K) :
    (Bicategory.precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q).hom ≫
      (tensorRecovery (tensor P Q)).hom =
    (Bicategory.associator (unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
      Bicategory.whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
        (tensorSourceComparison P Q).hom := by
  rw [show (Bicategory.precomp (pseudofunctor K) (unit G)).map (tensorStackComp P Q).hom =
      (Bicategory.associator (unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
        Bicategory.whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
          (tensorSourceComparison P Q).hom ≫ (tensorRecovery (tensor P Q)).inv from
    (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_preimage _]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem actualCompIso_recovery_component (P : Bibundle G H) (Q : Bibundle H K)
    (x : G.Object X) :
    (associator (regular G x) P Q).hom.comp
      (((tensorRecovery (tensor P Q)).hom.as.app (.mk (op X))).toNatTrans.app x) =
    (tensorMap Q.right Q.left
      (((tensorRecovery P).hom.as.app (.mk (op X))).toNatTrans.app x)).comp
      (((tensorSourceComparison P Q).hom.as.app (.mk (op X))).toNatTrans.app x) := by
  exact (comp_recovery_boundary P Q x).trans
    (congrArg (fun f =>
      (tensorMap Q.right Q.left
        (((tensorRecovery P).hom.as.app (.mk (op X))).toNatTrans.app x)).comp f)
      (tensorSourceComparison_component P Q x).symm)

private theorem actualCompIso_recovery (P : Bibundle G H) (Q : Bibundle H K) :
    (Bicategory.precomp (pseudofunctor K) (unit G)).map (actualCompIso P Q).hom ≫
      (tensorRecovery (tensor P Q)).hom =
    (Bicategory.associator (unit G) (tensorTransformation P) (tensorTransformation Q)).inv ≫
      Bicategory.whiskerRight (tensorRecovery P).hom (tensorTransformation Q) ≫
        (tensorSourceComparison P Q).hom := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (associator (regular G x) P Q).hom.comp
      (((tensorRecovery (tensor P Q)).hom.as.app Y).toNatTrans.app x) =
    (tensorMap Q.right Q.left (((tensorRecovery P).hom.as.app Y).toNatTrans.app x)).comp
      (((tensorSourceComparison P Q).hom.as.app Y).toNatTrans.app x)
  exact actualCompIso_recovery_component P Q x

/-- The all-stage balanced associator is exactly the existing chosen tensor-stack compositor. -/
theorem actualCompIso_eq_tensorStackComp (P : Bibundle G H) (Q : Bibundle H K) :
    actualCompIso P Q = tensorStackComp P Q := by
  apply Iso.ext
  apply (universalEquivalence G (pseudofunctor K)).fullyFaithfulFunctor.map_injective
  apply (cancel_mono (tensorRecovery (tensor P Q)).hom).1
  exact (actualCompIso_recovery P Q).trans (tensorStackComp_recovery P Q).symm

variable {L : Operations J} [L.Laws]

/-- The existing bibundle pentagon holds on every principal parameter, with actual tensor maps. -/
theorem principal_pentagon (T : Principal G X) (P : Bibundle G H)
    (Q : Bibundle H K) (R : Bibundle K L) :
    (tensorMap R.right R.left (associator T P Q).hom).comp
      ((associator T (tensor P Q) R).hom.comp
        (TensorMaps.map (Bundle.Map.ident T) (Bibundle.associator P Q R).hom)) =
    (associator (compositionRightBundle T P.right P.left) Q R).hom.comp
      (associator T P (tensor Q R)).hom := by
  have h := congrArg Bibundle.Map.toMap (Bibundle.pentagon (Discrete.ofPrincipal X T) P Q R).symm
  change Bundle.Map.comp
      (Bibundle.map (Bibundle.associator (Discrete.ofPrincipal X T) P Q).hom (𝟙 R)).toMap
      (Bundle.Map.comp (Bibundle.associator (Discrete.ofPrincipal X T) (tensor P Q) R).hom.toMap
        (Bibundle.map (𝟙 (Discrete.ofPrincipal X T)) (Bibundle.associator P Q R).hom).toMap) =
    Bundle.Map.comp (Bibundle.associator (tensor (Discrete.ofPrincipal X T) P) Q R).hom.toMap
      (Bibundle.associator (Discrete.ofPrincipal X T) P (tensor Q R)).hom.toMap at h
  rw [map_right_toMap (Bibundle.associator (Discrete.ofPrincipal X T) P Q).hom R,
    ← TensorMaps.map_bibundle (Bibundle.associator P Q R).hom (𝟙 (Discrete.ofPrincipal X T))] at h
  rw [← associator_toMap (Discrete.ofPrincipal X T) P Q,
    ← associator_toMap (Discrete.ofPrincipal X T) (tensor P Q) R,
    ← associator_toMap (tensor (Discrete.ofPrincipal X T) P) Q R,
    ← associator_toMap (Discrete.ofPrincipal X T) P (tensor Q R)] at h
  exact h

/-- The chosen compositor satisfies associativity on the actual stack maps. -/
theorem tensorStackComp_assoc (P : Bibundle G H) (Q : Bibundle H K) (R : Bibundle K L) :
    Bicategory.whiskerRight (tensorStackComp P Q).hom (tensorTransformation R) ≫
      (tensorStackComp (tensor P Q) R).hom ≫
        concreteStackAssignment.map (Bibundle.associator P Q R).hom =
    (Bicategory.associator (tensorTransformation P) (tensorTransformation Q)
      (tensorTransformation R)).hom ≫
      Bicategory.whiskerLeft (tensorTransformation P) (tensorStackComp Q R).hom ≫
        (tensorStackComp P (tensor Q R)).hom := by
  simp only [← actualCompIso_eq_tensorStackComp,
    ← TensorMaps.tensorModification_eq_concrete]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext T
  exact principal_pentagon T P Q R

/-- The bibundle triangle applies to every principal input. -/
theorem principal_triangle (T : Principal G X) (P : Bibundle G H) :
    (associator T (Bibundle.identity G) P).hom.comp
      (TensorMaps.map (Bundle.Map.ident T) (Bibundle.leftUnitor P).hom) =
    tensorMap P.right P.left (rightUnitor T).hom := by
  have h := congrArg Bibundle.Map.toMap (Bibundle.triangle (Discrete.ofPrincipal X T) P)
  change Bundle.Map.comp (Bibundle.associator (Discrete.ofPrincipal X T) (Bibundle.identity G) P).hom.toMap
      (Bibundle.map (𝟙 (Discrete.ofPrincipal X T)) (Bibundle.leftUnitor P).hom).toMap =
    (Bibundle.map (Bibundle.rightUnitor (Discrete.ofPrincipal X T)).hom (𝟙 P)).toMap at h
  rw [map_right_toMap (Bibundle.rightUnitor (Discrete.ofPrincipal X T)).hom P,
    ← TensorMaps.map_bibundle (Bibundle.leftUnitor P).hom (𝟙 (Discrete.ofPrincipal X T)),
    ← associator_toMap (Discrete.ofPrincipal X T) (Bibundle.identity G) P,
    ← rightUnitor_toMap (Discrete.ofPrincipal X T)] at h
  exact h

/-- The terminal unit law on principal parameters is inherited from the bibundle bicategory. -/
theorem principal_right_unit (T : Principal G X) (P : Bibundle G H) :
    (associator T P (Bibundle.identity H)).hom.comp
      (TensorMaps.map (Bundle.Map.ident T) (Bibundle.rightUnitor P).hom) =
    (rightUnitor (compositionRightBundle T P.right P.left)).hom := by
  have h := congrArg Bibundle.Map.toMap (Bicategory.rightUnitor_comp
    (show (⟨Discrete.operations X, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨G, inferInstance⟩ from
      Discrete.ofPrincipal X T)
    (show (⟨G, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨H, inferInstance⟩ from P)).symm
  change Bundle.Map.comp (Bibundle.associator (Discrete.ofPrincipal X T) P (Bibundle.identity H)).hom.toMap
      (Bibundle.map (𝟙 (Discrete.ofPrincipal X T)) (Bibundle.rightUnitor P).hom).toMap =
    (Bibundle.rightUnitor (tensor (Discrete.ofPrincipal X T) P)).hom.toMap at h
  rw [← TensorMaps.map_bibundle (Bibundle.rightUnitor P).hom (𝟙 (Discrete.ofPrincipal X T)),
    ← associator_toMap (Discrete.ofPrincipal X T) P (Bibundle.identity H),
    ← rightUnitor_toMap (tensor (Discrete.ofPrincipal X T) P)] at h
  exact h

/-- The chosen compositor and unit satisfy the left unit law on actual stack maps. -/
theorem tensorStackComp_left_unit (P : Bibundle G H) :
    (tensorStackComp (Bibundle.identity G) P).hom ≫
      concreteStackAssignment.map (Bibundle.leftUnitor P).hom =
    Bicategory.whiskerRight (tensorStackUnit (G := G)).hom (tensorTransformation P) ≫
      (Bicategory.leftUnitor (tensorTransformation P)).hom := by
  simp only [← actualCompIso_eq_tensorStackComp, ← actualUnitIso_eq_tensorStackUnit,
    ← TensorMaps.tensorModification_eq_concrete]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext T
  exact principal_triangle T P

/-- The chosen compositor and unit satisfy the right unit law on actual stack maps. -/
theorem tensorStackComp_right_unit (P : Bibundle G H) :
    (tensorStackComp P (Bibundle.identity H)).hom ≫
      concreteStackAssignment.map (Bibundle.rightUnitor P).hom =
    Bicategory.whiskerLeft (tensorTransformation P) (tensorStackUnit (G := H)).hom ≫
      (Bicategory.rightUnitor (tensorTransformation P)).hom := by
  simp only [← actualCompIso_eq_tensorStackComp, ← actualUnitIso_eq_tensorStackUnit,
    ← TensorMaps.tensorModification_eq_concrete]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext T
  exact principal_right_unit T P

end SquareKit.SheafGroupoid.Bibundle.TensorCoherence

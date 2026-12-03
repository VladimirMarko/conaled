import SquareKit.SmoothNativePrincipalRealization

/-! All smooth native equivariant maps and all split-bundle maps, with inverse translations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativePrincipalBundle.Map.Realization
open CategoryTheory ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open SmoothNativePrincipalBundle.Realization
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B E F : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  {G : Operations O A} [G.Laws] {S : G.Geometry (n := n)}
  {P : Principal (m := m) (B := B) (E := E) G S}
  {Q : Principal (m := m) (B := B) (E := F) G S} (f : Map P Q)

abbrev hom := map f.toFun f.smooth
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem hom_projection : hom f ≫ SmoothNativePrincipalBundle.Realization.projection Q.toRightAction = SmoothNativePrincipalBundle.Realization.projection P.toRightAction := by
  rw [hom, SmoothNativePrincipalBundle.Realization.projection, ← map_comp]
  change map _ _ = map _ _
  congr 1
  exact funext f.projection
omit [IsManifold (modelWithCorners m) ∞ B] in
omit [IsManifold (modelWithCorners n) ∞ A] in
theorem hom_anchor : hom f ≫ SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction = SmoothNativePrincipalBundle.Realization.anchor P.toRightAction := by
  rw [hom, SmoothNativePrincipalBundle.Realization.anchor, ← map_comp]
  change map _ _ = map _ _
  congr 1
  exact funext f.anchor

def domainMap : P.ActionDomain → Q.ActionDomain :=
  modelLift Q.anchor_smooth S.target_etale (fun q => f.toFun q.val.1) (fun q => q.val.2)
    (fun q => (f.anchor q.val.1).trans q.property)
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem domainMap_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (domainMap f) :=
  modelLift_smooth Q.anchor_smooth S.target_etale _ _ _
    (f.smooth.comp (sheets P.anchor_smooth S.target_etale).smooth_proj)
    (model_second_smooth P.anchor_smooth S.target_etale).continuous

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem domainMap_first : map (domainMap f) (domainMap_smooth f) ≫ first Q.toRightAction =
    first P.toRightAction ≫ hom f := by
  rw [first, first, hom, ← map_comp, ← map_comp]
  rfl
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem domainMap_second : map (domainMap f) (domainMap_smooth f) ≫ second Q.toRightAction =
    second P.toRightAction := by
  rw [second, ← map_comp]
  rfl
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem act_hom : act P.toRightAction ≫ hom f =
    map (domainMap f) (domainMap_smooth f) ≫ act Q.toRightAction := by
  rw [act, hom, act, ← map_comp, ← map_comp]
  congr 1
  exact funext f.equivariant

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionPair_hom {X : Sheaf SmoothOpenSite.topology Type}
    (e : X ⟶ object m E) (g : X ⟶ object n A)
    (hp : e ≫ SmoothNativePrincipalBundle.Realization.anchor P.toRightAction = g ≫ SmoothNativeGroupoid.Realization.target G S)
    (hq : (e ≫ hom f) ≫ SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction = g ≫ SmoothNativeGroupoid.Realization.target G S) :
    actionPair P.toRightAction e g hp ≫ map (domainMap f) (domainMap_smooth f) =
      actionPair Q.toRightAction (e ≫ hom f) g hq := by
  apply (square Q.toRightAction).hom_ext
  · change (_ ≫ _) ≫ first Q.toRightAction = _ ≫ first Q.toRightAction
    rw [Category.assoc, domainMap_first, ← Category.assoc, actionPair_first, actionPair_first]
  · change (_ ≫ _) ≫ second Q.toRightAction = _ ≫ second Q.toRightAction
    rw [Category.assoc, domainMap_second, actionPair_second, actionPair_second]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionMap_hom {X : Sheaf SmoothOpenSite.topology Type}
    (e : X ⟶ object m E) (g : X ⟶ object n A)
    (hp : e ≫ SmoothNativePrincipalBundle.Realization.anchor P.toRightAction = g ≫ SmoothNativeGroupoid.Realization.target G S)
    (hq : (e ≫ hom f) ≫ SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction = g ≫ SmoothNativeGroupoid.Realization.target G S) :
    actionMap P.toRightAction e g hp ≫ hom f =
      actionMap Q.toRightAction (e ≫ hom f) g hq := by
  change (actionPair P.toRightAction e g hp ≫ act P.toRightAction) ≫ hom f = _
  rw [Category.assoc, act_hom, ← Category.assoc, actionPair_hom f e g hp hq]
  rfl

/-- Every smooth equivariant map induces its actual map on the split fibers. -/
def toSheafMap : SheafGroupoid.Bundle.Map (Principal.Realization.toPrincipal P)
    (Principal.Realization.toPrincipal Q) where
  hom := SheafGroupoid.Bundle.FromTotal.familyMap (hom f) (hom_projection f) (hom_anchor f)
  equivariant x u v g z := by
    apply SheafGroupoid.Bundle.FromTotal.familyMap_equivariant
      (hom f) (hom_projection f) (hom_anchor f) (totalAction P.toRightAction) (totalAction Q.toRightAction)
    intro T e u v g he
    exact actionMap_hom f e g.map _ _

theorem toSheafMap_total : (toSheafMap f).totalMap ≫
    (SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display (SmoothNativeGroupoid.Realization.operations G S)
      (SmoothNativePrincipalBundle.Realization.projection Q.toRightAction)
      (SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction))).hom =
    (SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display (SmoothNativeGroupoid.Realization.operations G S)
      (SmoothNativePrincipalBundle.Realization.projection P.toRightAction)
      (SmoothNativePrincipalBundle.Realization.anchor P.toRightAction))).hom ≫ hom f :=
  SheafGroupoid.Bundle.FromTotal.familyMap_total (hom f) (hom_projection f) (hom_anchor f)

section Recovery
variable (k : SheafGroupoid.Bundle.Map (Principal.Realization.toPrincipal P)
  (Principal.Realization.toPrincipal Q))

def fromSheafHom : object m E ⟶ object m F := SheafGroupoid.Bundle.FromTotal.recoveredHom k.hom
def fromSheafFun : E → F := reconstruct (fromSheafHom k)
theorem fromSheafFun_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (fromSheafFun k) :=
  reconstruct_smooth (fromSheafHom k)
theorem fromSheafFun_map : map (fromSheafFun k) (fromSheafFun_smooth k) = fromSheafHom k :=
  map_reconstruct (fromSheafHom k)

theorem fromSheafFun_projection (x : E) : Q.projection (fromSheafFun k x) = P.projection x := by
  have he : map (Q.projection ∘ fromSheafFun k) (Q.projection_smooth.comp (fromSheafFun_smooth k)) =
      map P.projection P.projection_smooth := by
    rw [map_comp (fromSheafFun k) Q.projection (fromSheafFun_smooth k) Q.projection_smooth, fromSheafFun_map]
    exact SheafGroupoid.Bundle.FromTotal.recoveredHom_projection k.hom
  exact congrFun (map_injective _ _ he) x

theorem fromSheafFun_anchor (x : E) : Q.anchor (fromSheafFun k x) = P.anchor x := by
  have he : map (Q.anchor ∘ fromSheafFun k) (Q.anchor_smooth.comp (fromSheafFun_smooth k)) =
      map P.anchor P.anchor_smooth := by
    rw [map_comp (fromSheafFun k) Q.anchor (fromSheafFun_smooth k) Q.anchor_smooth, fromSheafFun_map]
    exact SheafGroupoid.Bundle.FromTotal.recoveredHom_anchor k.hom
  exact congrFun (map_injective _ _ he) x

def fromSheafDomain : P.ActionDomain → Q.ActionDomain :=
  modelLift Q.anchor_smooth S.target_etale (fun q => fromSheafFun k q.val.1) (fun q => q.val.2)
    (fun q => (fromSheafFun_anchor k q.val.1).trans q.property)
theorem fromSheafDomain_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (fromSheafDomain k) :=
  modelLift_smooth Q.anchor_smooth S.target_etale _ _ _
    ((fromSheafFun_smooth k).comp (sheets P.anchor_smooth S.target_etale).smooth_proj)
    (model_second_smooth P.anchor_smooth S.target_etale).continuous

theorem fromSheafDomain_first : map (fromSheafDomain k) (fromSheafDomain_smooth k) ≫ first Q.toRightAction =
    first P.toRightAction ≫ fromSheafHom k := by
  rw [← fromSheafFun_map k, first, first, ← map_comp, ← map_comp]
  rfl
theorem fromSheafDomain_second : map (fromSheafDomain k) (fromSheafDomain_smooth k) ≫ second Q.toRightAction =
    second P.toRightAction := by
  rw [second, ← map_comp]
  rfl

theorem fromSheafHom_act : act P.toRightAction ≫ fromSheafHom k =
    map (fromSheafDomain k) (fromSheafDomain_smooth k) ≫ act Q.toRightAction := by
  let u : (SmoothNativeGroupoid.Realization.operations G S).Object (object m P.ActionDomain) :=
    ⟨second P.toRightAction ≫ SmoothNativeGroupoid.Realization.source G S⟩
  let v : (SmoothNativeGroupoid.Realization.operations G S).Object (object m P.ActionDomain) :=
    ⟨first P.toRightAction ≫ SmoothNativePrincipalBundle.Realization.anchor P.toRightAction⟩
  let g : (SmoothNativeGroupoid.Realization.operations G S).Arrow u v :=
    ⟨second P.toRightAction,rfl,(square P.toRightAction).w.symm⟩
  have hh := SheafGroupoid.Bundle.FromTotal.recoveredHom_equivariant k.hom
    (totalAction P.toRightAction) (totalAction Q.toRightAction)
    (fun x _ _ g z => k.equivariant x g z) (first P.toRightAction) g rfl
  have hc : (first P.toRightAction ≫ fromSheafHom k) ≫
      SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction =
      second P.toRightAction ≫ SmoothNativeGroupoid.Realization.target G S := by
    rw [Category.assoc]
    have ha : fromSheafHom k ≫ SmoothNativePrincipalBundle.Realization.anchor Q.toRightAction =
        SmoothNativePrincipalBundle.Realization.anchor P.toRightAction :=
      SheafGroupoid.Bundle.FromTotal.recoveredHom_anchor k.hom
    rw [ha]
    exact (square P.toRightAction).w
  change (actionPair P.toRightAction (first P.toRightAction) (second P.toRightAction)
      (square P.toRightAction).w ≫ act P.toRightAction) ≫ fromSheafHom k =
    actionPair Q.toRightAction (first P.toRightAction ≫ fromSheafHom k) (second P.toRightAction) hc ≫
      act Q.toRightAction at hh
  have hp : actionPair P.toRightAction (first P.toRightAction) (second P.toRightAction)
      (square P.toRightAction).w = 𝟙 _ := by
    apply (square P.toRightAction).hom_ext
    · exact (actionPair_first _ _ _ _).trans (Category.id_comp _).symm
    · exact (actionPair_second _ _ _ _).trans (Category.id_comp _).symm
  have hq : actionPair Q.toRightAction (first P.toRightAction ≫ fromSheafHom k) (second P.toRightAction) hc =
      map (fromSheafDomain k) (fromSheafDomain_smooth k) := by
    apply (square Q.toRightAction).hom_ext
    · exact (actionPair_first _ _ _ _).trans (fromSheafDomain_first k).symm
    · exact (actionPair_second _ _ _ _).trans (fromSheafDomain_second k).symm
  rw [hp, Category.id_comp, hq] at hh
  exact hh

theorem fromSheafFun_equivariant (z : P.ActionDomain) :
    fromSheafFun k (P.act z) = Q.act (fromSheafDomain k z) := by
  have he : map (fromSheafFun k ∘ P.act) ((fromSheafFun_smooth k).comp P.act_smooth) =
      map (Q.act ∘ fromSheafDomain k) (Q.act_smooth.comp (fromSheafDomain_smooth k)) := by
    rw [map_comp P.act (fromSheafFun k) P.act_smooth (fromSheafFun_smooth k),
      map_comp (fromSheafDomain k) Q.act (fromSheafDomain_smooth k) Q.act_smooth, fromSheafFun_map]
    exact fromSheafHom_act k
  exact congrFun (map_injective _ _ he) z

/-- Every split-bundle map reconstructs a smooth native equivariant map. -/
def fromSheafMap : Map P Q where
  toFun := fromSheafFun k
  smooth := fromSheafFun_smooth k
  projection := fromSheafFun_projection k
  anchor := fromSheafFun_anchor k
  equivariant := fromSheafFun_equivariant k
end Recovery

@[simp] theorem fromSheafMap_toSheafMap : fromSheafMap (toSheafMap f) = f := by
  apply Map.ext
  change reconstruct (SheafGroupoid.Bundle.FromTotal.recoveredHom
    (SheafGroupoid.Bundle.FromTotal.familyMap (hom f) (hom_projection f) (hom_anchor f))) = f.toFun
  rw [SheafGroupoid.Bundle.FromTotal.recoveredHom_familyMap]
  exact reconstruct_map f.toFun f.smooth

@[simp] theorem toSheafMap_fromSheafMap
    (k : SheafGroupoid.Bundle.Map (Principal.Realization.toPrincipal P) (Principal.Realization.toPrincipal Q)) :
    toSheafMap (fromSheafMap k) = k := by
  apply SheafGroupoid.Bundle.Map.ext
  change SheafGroupoid.Bundle.FromTotal.familyMap (map (fromSheafFun k) (fromSheafFun_smooth k))
    (hom_projection (fromSheafMap k)) (hom_anchor (fromSheafMap k)) = k.hom
  simp only [fromSheafFun_map]
  exact SheafGroupoid.Bundle.FromTotal.familyMap_recoveredHom k.hom

/-- All smooth native equivariant maps and all split-bundle maps correspond. -/
def homEquiv : Map P Q ≃ SheafGroupoid.Bundle.Map
    (Principal.Realization.toPrincipal P) (Principal.Realization.toPrincipal Q) where
  toFun := toSheafMap
  invFun := fromSheafMap
  left_inv := fromSheafMap_toSheafMap
  right_inv := toSheafMap_fromSheafMap

@[simp] theorem toSheafMap_ident : toSheafMap (Map.ident P) =
    SheafGroupoid.Bundle.Map.ident (Principal.Realization.toPrincipal P) := by
  apply SheafGroupoid.Bundle.Map.ext
  change SheafGroupoid.Bundle.FromTotal.familyMap (map (id : E → E) contMDiff_id)
    (hom_projection (Map.ident P)) (hom_anchor (Map.ident P)) = 𝟙 _
  simp only [map_id]
  exact SheafGroupoid.Bundle.FromTotal.familyMap_id

@[simp] theorem toSheafMap_comp {H : Type} [TopologicalSpace H] [ChartedSpace (Space m) H]
    [IsManifold (modelWithCorners m) ∞ H]
    {R : Principal (m := m) (B := B) (E := H) G S} (g : Map Q R) :
    toSheafMap (f.comp g) = (toSheafMap f).comp (toSheafMap g) := by
  apply SheafGroupoid.Bundle.Map.ext
  change SheafGroupoid.Bundle.FromTotal.familyMap (map (g.toFun ∘ f.toFun) (g.smooth.comp f.smooth))
    (hom_projection (f.comp g)) (hom_anchor (f.comp g)) =
    SheafGroupoid.Bundle.FromTotal.familyMap (hom f) (hom_projection f) (hom_anchor f) ≫
      SheafGroupoid.Bundle.FromTotal.familyMap (hom g) (hom_projection g) (hom_anchor g)
  simp only [map_comp f.toFun g.toFun f.smooth g.smooth]
  exact SheafGroupoid.Bundle.FromTotal.familyMap_comp (hom f) (hom_projection f) (hom_anchor f)
    (hom g) (hom_projection g) (hom_anchor g)

end SquareKit.SmoothNativePrincipalBundle.Map.Realization

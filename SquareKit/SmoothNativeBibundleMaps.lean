import SquareKit.SmoothNativeBibundleRealization

/-! Native commuting actions on actual carriers, with all smooth biequivariant maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Map.Realization
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}



open SmoothNativeBibundle.Realization
variable {F : Type} [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  {P : Bibundle (E := E) G SG H SH} {Q : Bibundle (E := F) G SG H SH}
  (f : SmoothNativePrincipalBundle.Map P.right Q.right)

abbrev hom := map f.toFun f.smooth

def domainMap : P.LeftDomain → Q.LeftDomain :=
  modelLift Q.right.projection_smooth SG.source_etale (fun q => f.toFun q.val.1) (fun q => q.val.2)
    (fun q => (f.projection q.val.1).trans q.property)
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem domainMap_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (domainMap G SG f) :=
  modelLift_smooth Q.right.projection_smooth SG.source_etale _ _ _
    (f.smooth.comp (sheets P.right.projection_smooth SG.source_etale).smooth_proj)
    (model_second_smooth P.right.projection_smooth SG.source_etale).continuous

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem domainMap_first : map (domainMap G SG f) (domainMap_smooth G SG f) ≫ first G SG Q =
    first G SG P ≫ hom G SG f := by
  rw [first, first, hom, ← map_comp, ← map_comp]
  rfl
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem domainMap_second : map (domainMap G SG f) (domainMap_smooth G SG f) ≫ second G SG Q =
    second G SG P := by
  rw [second, ← map_comp]
  rfl
variable (k : Map P Q)

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem act_hom : act G SG P ≫ hom G SG k.toMap =
    map (domainMap G SG k.toMap) (domainMap_smooth G SG k.toMap) ≫ act G SG Q := by
  rw [act, hom, act, ← map_comp, ← map_comp]
  congr 1
  exact funext k.left_equivariant

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionPair_hom {X : Sheaf SmoothOpenSite.topology Type}
    (e : X ⟶ object m E) (g : X ⟶ object m C)
    (hp : e ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG)
    (hq : (e ≫ hom G SG f) ≫ projection G SG Q = g ≫ SmoothNativeGroupoid.Realization.source G SG) :
    actionPair G SG P e g hp ≫ map (domainMap G SG f) (domainMap_smooth G SG f) =
      actionPair G SG Q (e ≫ hom G SG f) g hq := by
  apply (square G SG Q).hom_ext
  · change (_ ≫ _) ≫ first G SG Q = _ ≫ first G SG Q
    rw [Category.assoc, domainMap_first, ← Category.assoc, actionPair_first, actionPair_first]
  · change (_ ≫ _) ≫ second G SG Q = _ ≫ second G SG Q
    rw [Category.assoc, domainMap_second, actionPair_second, actionPair_second]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_hom {X : Sheaf SmoothOpenSite.topology Type}
    (e : X ⟶ object m E) (g : X ⟶ object m C)
    (hp : e ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG)
    (hq : (e ≫ hom G SG k.toMap) ≫ projection G SG Q = g ≫ SmoothNativeGroupoid.Realization.source G SG) :
    actionMap G SG P e g hp ≫ hom G SG k.toMap =
      actionMap G SG Q (e ≫ hom G SG k.toMap) g hq := by
  change (actionPair G SG P e g hp ≫ act G SG P) ≫ hom G SG k.toMap = _
  rw [Category.assoc, act_hom, ← Category.assoc, actionPair_hom G SG k.toMap e g hp hq]
  rfl

/-- Every smooth biequivariant map acts on the existing split-sheaf bibundles. -/
def toSheafMap : SheafGroupoid.Bibundle.Map (toBibundle G SG P) (toBibundle G SG Q) where
  toMap := SmoothNativePrincipalBundle.Map.Realization.toSheafMap k.toMap
  left_equivariant g l z := by
    apply SheafGroupoid.Bundle.FromTotal.LeftAction.familyMap_equivariant
      (totalLeftAction G SG P) (totalLeftAction G SG Q)
      (hom G SG k.toMap)
      (SmoothNativePrincipalBundle.Map.Realization.hom_projection k.toMap)
      (SmoothNativePrincipalBundle.Map.Realization.hom_anchor k.toMap)
    intro T e u v g he
    exact actionMap_hom G SG k e g.map _ _

/-- All-stage equivariance determines the native action on its represented domain. -/
theorem left_equivariant_of_action
    (hf : ∀ {T : Sheaf SmoothOpenSite.topology Type} (e : T ⟶ object m E)
      {x y : (SmoothNativeGroupoid.Realization.operations G SG).Object T}
      (g : (SmoothNativeGroupoid.Realization.operations G SG).Arrow x y) he,
      (totalLeftAction G SG P).act e g he ≫ hom G SG f =
        (totalLeftAction G SG Q).act (e ≫ hom G SG f) g
          (by rw [Category.assoc, SmoothNativePrincipalBundle.Map.Realization.hom_projection f, he]))
    (z : P.LeftDomain) : f.toFun (P.left.act z) =
      Q.left.act ⟨(f.toFun z.val.1,z.val.2),(f.projection z.val.1).trans z.property⟩ := by
  let g : (SmoothNativeGroupoid.Realization.operations G SG).Arrow
      ⟨first G SG P ≫ projection G SG P⟩
      ⟨second G SG P ≫ SmoothNativeGroupoid.Realization.target G SG⟩ := {
    map := second G SG P
    source := (square G SG P).w.symm
    target := rfl }
  have h := hf (first G SG P) g rfl
  change actionPair G SG P (first G SG P) (second G SG P) _ ≫ act G SG P ≫ hom G SG f =
    actionPair G SG Q (first G SG P ≫ hom G SG f) (second G SG P) _ ≫ act G SG Q at h
  have hs : actionPair G SG P (first G SG P) (second G SG P) (square G SG P).w = 𝟙 _ := by
    apply (square G SG P).hom_ext
    · change _ ≫ first G SG P = _ ≫ first G SG P
      simp only [actionPair_first, Category.id_comp]
    · change _ ≫ second G SG P = _ ≫ second G SG P
      simp only [actionPair_second, Category.id_comp]
  have ht (hc : (first G SG P ≫ hom G SG f) ≫ projection G SG Q =
      second G SG P ≫ SmoothNativeGroupoid.Realization.source G SG) :
      actionPair G SG Q (first G SG P ≫ hom G SG f) (second G SG P) hc =
        map (domainMap G SG f) (domainMap_smooth G SG f) := by
    apply (square G SG Q).hom_ext
    · exact (actionPair_first _ _ _ _ _ _).trans (domainMap_first G SG f).symm
    · exact (actionPair_second _ _ _ _ _ _).trans (domainMap_second G SG f).symm
  rw [hs, Category.id_comp, ht] at h
  have he : map (f.toFun ∘ P.left.act) (f.smooth.comp P.left.smooth) =
      map (Q.left.act ∘ domainMap G SG f) (Q.left.smooth.comp (domainMap_smooth G SG f)) := by
    rw [map_comp P.left.act f.toFun P.left.smooth f.smooth,
      map_comp (domainMap G SG f) Q.left.act (domainMap_smooth G SG f) Q.left.smooth]
    exact h
  exact congrFun (map_injective _ _ he) z

/-- Reverse translation derives the left law from all-stage split-family equivariance. -/
def fromSheafMap (t : SheafGroupoid.Bibundle.Map (toBibundle G SG P) (toBibundle G SG Q)) : Map P Q where
  toMap := SmoothNativePrincipalBundle.Map.Realization.fromSheafMap t.toMap
  left_equivariant := by
    apply left_equivariant_of_action
    intro T e x y g he
    apply SheafGroupoid.Bundle.FromTotal.LeftAction.action_equivariant_of_family
      (totalLeftAction G SG P) (totalLeftAction G SG Q)
      (hom G SG (SmoothNativePrincipalBundle.Map.Realization.fromSheafMap t.toMap))
      (SmoothNativePrincipalBundle.Map.Realization.hom_projection _)
      (SmoothNativePrincipalBundle.Map.Realization.hom_anchor _)
    intro U x y g l z
    have ht := congrArg (fun v : SheafGroupoid.Bundle.Map
      (SmoothNativePrincipalBundle.Principal.Realization.toPrincipal P.right)
      (SmoothNativePrincipalBundle.Principal.Realization.toPrincipal Q.right) => v.hom)
      (SmoothNativePrincipalBundle.Map.Realization.toSheafMap_fromSheafMap t.toMap)
    change SheafGroupoid.Bundle.FromTotal.familyMap
      (hom G SG (SmoothNativePrincipalBundle.Map.Realization.fromSheafMap t.toMap))
      (SmoothNativePrincipalBundle.Map.Realization.hom_projection _)
      (SmoothNativePrincipalBundle.Map.Realization.hom_anchor _) = t.toMap.hom at ht
    rw [ht]
    exact t.left_equivariant g l z

@[simp] theorem fromSheafMap_toSheafMap : fromSheafMap G SG (toSheafMap G SG k) = k := by
  apply Map.ext
  exact SmoothNativePrincipalBundle.Map.Realization.fromSheafMap_toSheafMap k.toMap

@[simp] theorem toSheafMap_fromSheafMap
    (t : SheafGroupoid.Bibundle.Map (toBibundle G SG P) (toBibundle G SG Q)) :
    toSheafMap G SG (fromSheafMap G SG t) = t := by
  apply SheafGroupoid.Bibundle.Map.ext
  exact SmoothNativePrincipalBundle.Map.Realization.toSheafMap_fromSheafMap t.toMap

/-- Full comparison of all smooth biequivariant maps on the two actual carriers. -/
def homEquiv : Map P Q ≃ SheafGroupoid.Bibundle.Map (toBibundle G SG P) (toBibundle G SG Q) where
  toFun := toSheafMap G SG
  invFun := fromSheafMap G SG
  left_inv := fromSheafMap_toSheafMap G SG
  right_inv := toSheafMap_fromSheafMap G SG

@[simp] theorem toSheafMap_ident : toSheafMap G SG (Map.ident P) =
    SheafGroupoid.Bibundle.Map.ident (toBibundle G SG P) := by
  apply SheafGroupoid.Bibundle.Map.ext
  exact SmoothNativePrincipalBundle.Map.Realization.toSheafMap_ident

@[simp] theorem toSheafMap_comp {D : Type} [TopologicalSpace D] [ChartedSpace (Space m) D]
    [IsManifold (modelWithCorners m) ∞ D] {R : Bibundle (E := D) G SG H SH} (l : Map Q R) :
    toSheafMap G SG (k.comp l) = (toSheafMap G SG k).comp (toSheafMap G SG l) := by
  apply SheafGroupoid.Bibundle.Map.ext
  exact SmoothNativePrincipalBundle.Map.Realization.toSheafMap_comp k.toMap l.toMap

end SquareKit.SmoothNativeBibundle.Map.Realization

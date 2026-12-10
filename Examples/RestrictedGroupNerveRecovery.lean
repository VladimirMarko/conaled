import SquareKit.Internal.Cubical.StructureMapNaturality.Recovery
import SquareKit.Internal.Cubical.HomotopyLevelTransport
import SquareKit.Internal.Cubical.HomotopyIsoSubstitution
import Examples.RestrictedGroupNerveComparison
import SquareKit.Internal.Cubical.NormalizedFillingSubstitution
import SquareKit.Internal.Cubical.CompositionMap

/-! Recovery boundary identifications and whole two-path restriction. -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.NativeRecoverySquares
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
theorem left_right {p q : Term (StructureIdentity.Native.equivalences D s t)}
    (L : Term (homogeneousPath _ p q)) :
    Term.reindex (left D a b s t L) (intervalSub (endpointSub Γ true)) =
      pathApp (explicitLeftInverseAt D a s b t q) :=
  (RecoveryNaturality.square_right (explicitMap D a s b t ≫ explicitInverse D a s b t) (𝟙 _) (explicitLeftInverse D a s b t) L).trans
    (RecoveryEvaluation.left D a b s t q)
theorem left_left {p q : Term (StructureIdentity.Native.equivalences D s t)}
    (L : Term (homogeneousPath _ p q)) :
    Term.reindex (left D a b s t L) (intervalSub (endpointSub Γ false)) =
      pathApp (explicitLeftInverseAt D a s b t p) :=
  (RecoveryNaturality.square_left (explicitMap D a s b t ≫ explicitInverse D a s b t) (𝟙 _) (explicitLeftInverse D a s b t) L).trans
    (RecoveryEvaluation.left D a b s t p)
set_option backward.isDefEq.respectTransparency false in
theorem right_right
    {p q : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))}
    (L : Term (homogeneousPath _ p q)) :
    Term.reindex (right D a b s t L) (intervalSub (endpointSub Γ true)) =
      pathApp (explicitRightInverseAt D a s b t q) := by
  unfold right
  rw [RecoveryNaturality.square_right]
  exact RecoveryEvaluation.right D a b s t q
set_option backward.isDefEq.respectTransparency false in
theorem right_left
    {p q : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))}
    (L : Term (homogeneousPath _ p q)) :
    Term.reindex (right D a b s t L) (intervalSub (endpointSub Γ false)) =
      pathApp (explicitRightInverseAt D a s b t p) := by
  unfold right
  rw [RecoveryNaturality.square_left]
  exact RecoveryEvaluation.right D a b s t p
end Examples.RestrictedGroupNerveComparison.NativeRecoverySquares

namespace SquareKit.Cubical.Cartesian.RestrictionTwoPath
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    {B : Family (restrict Γ)} (k : restrictFamily A ⟶ B)
    {a b : Presheaf.Term A}
    {p q : Presheaf.Term (Presheaf.homogeneousPath A a b)}
def pathMap := (homogeneousIso A a b).hom ≫ homogeneousMap k (restrictTerm a) (restrictTerm b)
theorem map_section (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) :
    Term.map (pathMap k) (restrictTerm p) = homogeneousPathMap k (homogeneousTerm p) := by
  apply pathApp_injective
  rfl
def map (H : Presheaf.Term (Presheaf.homogeneousPath (Presheaf.homogeneousPath A a b) p q)) :
    Term (homogeneousPath
      (homogeneousPath B (Term.map k (restrictTerm a)) (Term.map k (restrictTerm b)))
      (homogeneousPathMap k (homogeneousTerm p)) (homogeneousPathMap k (homogeneousTerm q))) :=
  Term.map (eqToIso (congrArg₂ (homogeneousPath _)
    (map_section k p) (map_section k q))).hom
    (homogeneousPathMap (pathMap k) (homogeneousTerm H))
theorem map_original {C : Presheaf.Family Γ} (f : C ⟶ A)
    {x y : Presheaf.Term C} (p : Presheaf.Term (Presheaf.homogeneousPath C x y)) :
    homogeneousPathMap k (homogeneousTerm (Presheaf.homogeneousPathMap f p)) =
      homogeneousPathMap (restrictFamilyMap f ≫ k) (homogeneousTerm p) := by
  apply pathApp_injective
  rfl
end SquareKit.Cubical.Cartesian.RestrictionTwoPath



namespace SquareKit.Cubical.Cartesian.NativeRecoveryEvaluation
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
section Generic
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (g : B ⟶ A)
def rightValue
    (H : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (b : Term B) : Term (homogeneousPath B (Term.map f (Term.map g b)) b) :=
  homogeneousReindex H (pair (𝟙 Γ) b)
def leftValue
    (H : Term (homogeneousPath (reindex A (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g)
        (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))) (generic A)))
    (a : Term A) : Term (homogeneousPath A (Term.map g (Term.map f a)) a) :=
  homogeneousReindex H (pair (𝟙 Γ) a)
end Generic
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
theorem left (q : Term (StructureIdentity.Native.equivalences D s t)) :
    leftValue (explicitMap D a s b t) (explicitInverse D a s b t)
      (explicitLeftInverse D a s b t) q = explicitLeftInverseAt D a s b t q := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
theorem right (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :
    rightValue (explicitMap D a s b t) (explicitInverse D a s b t)
      (explicitRightInverse D a s b t) p = explicitRightInverseAt D a s b t p := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
end SquareKit.Cubical.Cartesian.NativeRecoveryEvaluation

namespace SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (H : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (a : Term A)
noncomputable def atPoint : Term (homogeneousPath
    (homogeneousPath B (Term.map f (Term.map g (Term.map f a))) (Term.map f a))
    (homogeneousPathMap f
      (NativeRecoveryEvaluation.leftValue f g (E.chosenLeftInverse FA hFA g H) a))
    (NativeRecoveryEvaluation.rightValue f g H (Term.map f a))) :=
  let σ := pair (𝟙 Γ) a
  let f' := Functor.whiskerLeft (projection A).mapElements f
  let g' := Functor.whiskerLeft (projection A).mapElements g
  let v := Term.map f' (generic A)
  let J := EquivalenceFamilies.homogeneousReindexIso (reindex B (projection A))
    (Term.map f' (Term.map g' v)) v σ
  homogeneousPathMap J.hom (homogeneousReindex (triangle E FA hFA FB hFB g H) σ)
end SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle

namespace SquareKit.Cubical.Cartesian.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
set_option backward.isDefEq.respectTransparency false in
noncomputable def triangleValues (q : Term (StructureIdentity.Native.equivalences D s t)) :
    Term (homogeneousPath
      (homogeneousPath (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))
        (Term.map (explicitMap D a s b t) (Term.map (explicitInverse D a s b t)
          (Term.map (explicitMap D a s b t) q))) (Term.map (explicitMap D a s b t) q))
      (homogeneousPathMap (explicitMap D a s b t)
        (NativeRecoveryEvaluation.leftValue (explicitMap D a s b t) (explicitInverse D a s b t)
          (explicitLeftInverse D a s b t) q))
      (NativeRecoveryEvaluation.rightValue (explicitMap D a s b t) (explicitInverse D a s b t)
        (explicitRightInverse D a s b t) (Term.map (explicitMap D a s b t) q))) := by
  unfold explicitLeftInverse StructuredIdentity.TotalRecovery.leftInverse
  dsimp only [explicitInverse, explicitRightInverse, domainFilling]
  exact NativeChosenLeftTriangle.atPoint (f := explicitMap D a s b t) (explicitEquivalence D a s b t)
    (domainFilling D a b s t).1 (domainFilling D a b s t).2
    (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
    (StructuredIdentity.TotalRecovery.inverse (explicitMap D a s b t) (explicitEquivalence D a s b t))
    (StructuredIdentity.TotalRecovery.rightInverse (explicitMap D a s b t) (explicitEquivalence D a s b t)) q

noncomputable def triangleNamed (q : Term (StructureIdentity.Native.equivalences D s t)) :
    Term (homogeneousPath
      (homogeneousPath (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))
        (Term.map (explicitMap D a s b t) (Term.map (explicitInverse D a s b t)
          (Term.map (explicitMap D a s b t) q))) (Term.map (explicitMap D a s b t) q))
      (homogeneousPathMap (explicitMap D a s b t) (explicitLeftInverseAt D a s b t q))
      (explicitRightInverseAt D a s b t (Term.map (explicitMap D a s b t) q))) := by
  let hL := NativeRecoveryEvaluation.left D a b s t q
  let hR := NativeRecoveryEvaluation.right D a b s t (Term.map (explicitMap D a s b t) q)
  exact Term.map (Examples.RestrictedGroupNerveComparison.Pointed.endpointChangeIso
    (congrArg (homogeneousPathMap (explicitMap D a s b t)) hL) hR).hom
    (triangleValues D a b s t q)

end SquareKit.Cubical.Cartesian.StructuredChosenTriangle

namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def targetTriangle
    (q : Cartesian.Term (Cartesian.StructureIdentity.Native.equivalences .carrier
      (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ))) :=
  Cartesian.StructuredChosenTriangle.triangleNamed .carrier
    (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) q
noncomputable def recoveredRecord
    (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ)))) :=
  Cartesian.Term.map (PointedRecordComparison.comparison G Γ)
    (Cartesian.restrictTerm (Presheaf.Term.map
      (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
        (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)) p))
noncomputable def targetRightTriangle
    (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ)))) :=
  targetTriangle G Γ (recoveredRecord G Γ p)
end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment





namespace SquareKit.Cubical.Cartesian
open CategoryTheory
universe u
 theorem pathApp_map_comp {Γ : Context.{u}} {A B C : Family Γ} (f : A ⟶ B) (g : B ⟶ C)
    {a b : Term A} (p : Term (homogeneousPath A a b)) :
    pathApp (homogeneousPathMap g (homogeneousPathMap f p)) = pathApp (homogeneousPathMap (f ≫ g) p) := by
  apply Term.ext
  intro x
  rfl
end SquareKit.Cubical.Cartesian
namespace Examples.RestrictedGroupNerveComparison.GenericRecoveryMap
open CategoryTheory SquareKit.Cubical
universe u
variable {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ}
    {C D : Cartesian.Family (Cartesian.restrict Γ)}
theorem fromLeft_map (f : A ⟶ B) (g : B ⟶ A) (h : Cartesian.restrictFamily A ⟶ C)
    (k : C ⟶ D) (q : Presheaf.Term A)
    (L : Presheaf.Term (Presheaf.homogeneousPath A (Presheaf.Term.map g (Presheaf.Term.map f q)) q)) :
    Cartesian.pathApp (Cartesian.homogeneousPathMap k (fromLeft f g h q L)) =
      Cartesian.pathApp (fromLeft f g (h ≫ k) q L) :=
  Cartesian.pathApp_map_comp h k (Cartesian.homogeneousTerm L)
end Examples.RestrictedGroupNerveComparison.GenericRecoveryMap
namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def sourceInverse := Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
  (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)
noncomputable def targetInverse := Cartesian.StructuredIdentity.UaComparison.explicitInverse .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ)
noncomputable def mappedLeft
    (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
      (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ))) :=
  GenericRecoveryMap.fromLeft (StructuredPathComparison.sourceForward G Γ) (sourceInverse G Γ)
    (PointedRecordComparison.comparison G Γ) q
    (Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) q)

noncomputable def leftSquare
    (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
      (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ))) :=
  NativeRecoverySquares.left .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) (mappedLeft G Γ q)
variable (q : Presheaf.Term (Presheaf.StructureIdentity.Native.equivalences .carrier
      (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)))
theorem mappedLeft_forward :
    Cartesian.pathApp (Cartesian.homogeneousPathMap (StructuredPathComparison.targetForward G Γ) (mappedLeft G Γ q)) =
      Cartesian.pathApp (StructuredPathComparison.forward G Γ q) := by
  unfold mappedLeft StructuredPathComparison.forward
  exact GenericRecoveryMap.fromLeft_map (Γ := Presheaf.raisedContext Γ)
    (StructuredPathComparison.sourceForward G Γ) (sourceInverse G Γ)
    (PointedRecordComparison.comparison G Γ) (StructuredPathComparison.targetForward G Γ) q
    (Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
      (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) q)

end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment

namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def recordToPath := PointedRecordComparison.comparison G Γ ≫ StructuredPathComparison.targetForward G Γ
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
noncomputable def sourceTriangle :=
  Presheaf.StructuredChosenTriangle.otherTriangleNamed .carrier
    (sourceCode G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) p
noncomputable def mappedSourceTriangle :=
  Cartesian.RestrictionTwoPath.map (recordToPath G Γ) (sourceTriangle G Γ p)
noncomputable def sourceRight := Presheaf.StructuredIdentity.UaComparison.explicitRightInverseAt .carrier
  (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) p
noncomputable def sourceLeftAfterInverse := Presheaf.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
  (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)
  (Presheaf.Term.map (sourceInverse G Γ) p)
noncomputable def mappedLeftAfterInverse :=
  Cartesian.homogeneousPathMap (recordToPath G Γ) (Cartesian.homogeneousTerm (sourceLeftAfterInverse G Γ p))

end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment

namespace Examples.RestrictedGroupNerveComparison.NativeRecoverySquares
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
    {p q : Term (StructureIdentity.Native.equivalences D s t)}
    (L : Term (homogeneousPath _ p q))
theorem left_zero :
    Term.reindex (left D a b s t L) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousPathMap (explicitMap D a s b t ≫ explicitInverse D a s b t) L) := by
  unfold left
  exact RecoveryNaturality.square_zero _ _ _ _
theorem left_one :
    Term.reindex (left D a b s t L) (endpointSub (total (interval Γ)) true) = pathApp L := by
  have h := RecoveryNaturality.square_one (explicitMap D a s b t ≫ explicitInverse D a s b t)
    (𝟙 _) (explicitLeftInverse D a s b t) L
  refine h.trans ?_
  apply Term.ext
  intro x
  rfl
end Examples.RestrictedGroupNerveComparison.NativeRecoverySquares

namespace Examples.RestrictedGroupNerveComparison.RebuiltPointSubstitution
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
noncomputable def sourceDecoder :
    Presheaf.reindex (Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ)) (Presheaf.raisedSub σ) ≅
      Presheaf.SmallUniverse.liftedDecode (sourceCode G Δ) :=
  eqToIso (congrArg Presheaf.SmallUniverse.liftedDecode (Presheaf.GroupNerve.code_reindex G σ).symm)
theorem sourcePoint :
    Presheaf.Term.map (sourceDecoder G σ).hom
      (Presheaf.Term.reindex (Pointed.sourcePoint G Γ) (Presheaf.raisedSub σ)) =
      Pointed.sourcePoint G Δ := by
  apply Presheaf.Term.ext
  intro x
  rfl
noncomputable def targetDecoder :
    Cartesian.reindex (Cartesian.SmallUniverse.liftedDecode (targetCode G Γ))
      (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)) ≅
      Cartesian.SmallUniverse.liftedDecode (targetCode G Δ) :=
  eqToIso (congrArg Cartesian.SmallUniverse.liftedDecode
    (Cartesian.GroupNerve.code_reindex G (Functor.whiskerLeft Cartesian.inclusion.op σ)).symm)
theorem targetPoint :
    Cartesian.Term.map (targetDecoder G σ).hom
      (Cartesian.Term.reindex (Pointed.targetPoint G Γ)
        (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) =
      Pointed.targetPoint G Δ := by
  apply Cartesian.Term.ext
  intro x
  rfl
theorem sourceObject :
    Presheaf.Term.map (Presheaf.StructureIdentity.Native.objectsReindexIso .carrier (Presheaf.raisedSub σ)).hom
      (Presheaf.Term.reindex (Presheaf.StructureIdentity.Native.objectOf .carrier
        (sourceCode G Γ) (Pointed.sourcePoint G Γ)) (Presheaf.raisedSub σ)) =
      Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Δ) (Pointed.sourcePoint G Δ) := by
  apply Presheaf.Term.ext
  intro x
  rfl
theorem targetObject :
    Cartesian.Term.map (Cartesian.StructureIdentity.Native.objectsReindexIso .carrier
      (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))).hom
      (Cartesian.Term.reindex (Cartesian.StructureIdentity.Native.objectOf .carrier
        (targetCode G Γ) (Pointed.targetPoint G Γ))
        (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) =
      Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Δ) (Pointed.targetPoint G Δ) := by
  apply Cartesian.Term.ext
  intro x
  rfl
noncomputable def sourcePath
    (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ)))) :=
  Presheaf.Term.map (Presheaf.OriginalSquareRectification.endpointIso
    (sourceObject G σ) (sourceObject G σ)).hom
    (Presheaf.homogeneousPathMap
      (Presheaf.StructureIdentity.Native.objectsReindexIso .carrier (Presheaf.raisedSub σ)).hom
      (Presheaf.homogeneousReindex p (Presheaf.raisedSub σ)))
noncomputable def targetPath
    (p : Cartesian.Term (Cartesian.homogeneousPath
      (Cartesian.StructureIdentity.Native.objects .carrier (Cartesian.raisedContext (Cartesian.restrict Γ)))
      (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ))
      (Cartesian.StructureIdentity.Native.objectOf .carrier (targetCode G Γ) (Pointed.targetPoint G Γ)))) :=
  Cartesian.Term.map (Cartesian.PathMapCoherence.endpointIso
    (targetObject G σ) (targetObject G σ)).hom
    (Cartesian.homogeneousPathMap
      (Cartesian.StructureIdentity.Native.objectsReindexIso .carrier
        (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))).hom
      (Cartesian.homogeneousReindex p (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))))
end Examples.RestrictedGroupNerveComparison.RebuiltPointSubstitution

namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
theorem rightMateBoundary : type_of% (Cartesian.RestrictionTwoPath.map_original
    (recordToPath G Γ) (sourceInverse G Γ) (sourceRight G Γ p)) :=
  Cartesian.RestrictionTwoPath.map_original (recordToPath G Γ) (sourceInverse G Γ) (sourceRight G Γ p)
end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment

namespace SquareKit.Cubical.Cartesian.RestrictionTwoPath
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A B : Presheaf.Family Γ} {C : Family (restrict Γ)}
    (g : B ⟶ A) (k : restrictFamily A ⟶ C) {x y : Presheaf.Term B}
    (p : Presheaf.Term (Presheaf.homogeneousPath B x y))
    (q : Presheaf.Term (Presheaf.homogeneousPath A (Presheaf.Term.map g x) (Presheaf.Term.map g y)))
    (H : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.homogeneousPath A (Presheaf.Term.map g x) (Presheaf.Term.map g y))
      (Presheaf.homogeneousPathMap g p) q))
def mapPrecomp := Term.map (PathMapCoherence.endpointIso (map_original k g p) rfl).hom (map k H)
end SquareKit.Cubical.Cartesian.RestrictionTwoPath
namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
    {C : Cartesian.Family (Cartesian.restrict Γ)}
    (k : Cartesian.restrictFamily (StructureIdentity.Native.equivalences D s t) ⟶ C)
    (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t)))
noncomputable def restrictedOther :=
  Cartesian.RestrictionTwoPath.mapPrecomp (explicitInverse D a s b t) k
    (explicitRightInverseAt D a s b t p)
    (explicitLeftInverseAt D a s b t (Term.map (explicitInverse D a s b t) p))
    (otherTriangleNamed D a b s t p)
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle
namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
noncomputable def rightMate := Presheaf.StructuredChosenTriangle.restrictedOther .carrier
  (sourceCode G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ)
  (recordToPath G Γ) p
end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment

namespace Examples.RestrictedGroupNerveComparison.RebuiltRepresentation
open CategoryTheory SquareKit.Cubical
theorem conjugate_square {C : Type*} [Category C] {A B D : C}
    (i : A ≅ B) (j : D ≅ B) (m : B ⟶ B) :
    (i.hom ≫ m ≫ i.inv) ≫ (i.hom ≫ j.inv) =
      (i.hom ≫ j.inv) ≫ (j.hom ≫ m ≫ j.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
noncomputable def sourceDecoder :
    Presheaf.reindex (Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ)) (Presheaf.raisedSub σ) ≅
      Presheaf.SmallUniverse.liftedDecode (sourceCode G Δ) :=
  Functor.isoWhiskerLeft (Presheaf.raisedSub σ).mapElements (sourceIso G Γ) ≪≫ (sourceIso G Δ).symm
noncomputable def targetDecoder :
    Cartesian.reindex (Cartesian.SmallUniverse.liftedDecode (targetCode G Γ))
      (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)) ≅
      Cartesian.SmallUniverse.liftedDecode (targetCode G Δ) :=
  Functor.isoWhiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements
    (targetIso G Γ) ≪≫ (targetIso G Δ).symm
set_option backward.isDefEq.respectTransparency false in
theorem sourceAut (e : G ≃* G) :
    Functor.whiskerLeft (Presheaf.raisedSub σ).mapElements
      (Examples.RestrictedGroupNerveComparison.sourceAut G Γ e).hom ≫ (sourceDecoder G σ).hom =
      (sourceDecoder G σ).hom ≫ (Examples.RestrictedGroupNerveComparison.sourceAut G Δ e).hom := by
  exact conjugate_square (Functor.isoWhiskerLeft (Presheaf.raisedSub σ).mapElements (sourceIso G Γ))
    (sourceIso G Δ) (Presheaf.Raising.iso (Presheaf.GroupNerve.autIso e Δ)).hom
set_option backward.isDefEq.respectTransparency false in
theorem targetAut (e : G ≃* G) :
    Functor.whiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements
      (Examples.RestrictedGroupNerveComparison.targetAut G Γ e).hom ≫ (targetDecoder G σ).hom =
      (targetDecoder G σ).hom ≫ (Examples.RestrictedGroupNerveComparison.targetAut G Δ e).hom := by
  exact conjugate_square
    (Functor.isoWhiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements (targetIso G Γ))
    (targetIso G Δ) (Cartesian.Raising.iso (Cartesian.GroupNerve.autIso e (Cartesian.restrict Δ))).hom
theorem sourcePoint :
    Presheaf.Term.map (sourceDecoder G σ).hom
      (Presheaf.Term.reindex (Pointed.sourcePoint G Γ) (Presheaf.raisedSub σ)) =
      Pointed.sourcePoint G Δ := by
  apply Presheaf.Term.ext
  intro x
  exact congrArg ((sourceIso G Δ).inv.app x)
    ((sourceIso G Γ).inv_hom_id_app_apply ((Presheaf.raisedSub σ).mapElements.obj x) _)
theorem targetPoint :
    Cartesian.Term.map (targetDecoder G σ).hom
      (Cartesian.Term.reindex (Pointed.targetPoint G Γ)
        (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))) =
      Pointed.targetPoint G Δ := by
  apply Cartesian.Term.ext
  intro x
  exact congrArg ((targetIso G Δ).inv.app x)
    ((targetIso G Γ).inv_hom_id_app_apply
      ((Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements.obj x) _)
theorem raising_eqToIso {Ξ : Presheaf.Context.{0}} {A B : Presheaf.Family Ξ} (h : A = B) :
    Presheaf.Raising.iso (eqToIso h) = eqToIso (congrArg Presheaf.Raising.family h) := by
  cases h
  apply Iso.ext
  rfl
theorem sourceIso_eq (Ξ : Presheaf.Context.{0}) :
    sourceIso G Ξ = eqToIso (congrArg Presheaf.Raising.family
      (Presheaf.LocalFamily.decode_code_family_eq (Presheaf.GroupNerve.localFamily G Ξ))) := by
  unfold sourceIso Presheaf.GroupNerve.decodedIso
  rw [Presheaf.LocalFamily.decodeCodeIso_eq]
  exact raising_eqToIso _
theorem whisker_eqToIso {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) {A B : D ⥤ E} (h : A = B) :
    Functor.isoWhiskerLeft F (eqToIso h) = eqToIso (congrArg (fun X => F ⋙ X) h) := by
  cases h
  apply Iso.ext
  rfl
theorem conjugate_eqToIso {C : Type*} [Category C] {A B D : C} (h : A = B) (k : D = B) :
    eqToIso h ≪≫ (eqToIso k).symm = eqToIso (h.trans k.symm) := by
  cases h
  cases k
  apply Iso.ext
  simp
set_option backward.isDefEq.respectTransparency false in
theorem sourceDecoder_eq : sourceDecoder G σ = RebuiltPointSubstitution.sourceDecoder G σ := by
  unfold sourceDecoder
  rw [sourceIso_eq, sourceIso_eq, whisker_eqToIso, conjugate_eqToIso]
  rfl
theorem cartesian_eqToIso_heq {Ξ : Cartesian.Context.{0}} {A B : Cartesian.Family Ξ}
    (h : A = B) (x : Ξ.Elements) (v : A.obj x) : HEq ((eqToIso h).hom.app x v) v := by
  cases h
  rfl
theorem cartesian_decodeIso_eq {Ξ : Cartesian.Context.{0}} (A : Cartesian.LocalFamily Ξ) :
    A.decodeCodeIso = eqToIso A.decode_code_eq := by
  apply Iso.ext
  ext x a
  exact eq_of_heq ((A.decodeCodeIso_hom_heq x a).trans
    (cartesian_eqToIso_heq A.decode_code_eq x a).symm)
theorem cartesian_raising_eqToIso {Ξ : Cartesian.Context.{0}} {A B : Cartesian.Family Ξ} (h : A = B) :
    Cartesian.Raising.iso (eqToIso h) = eqToIso (congrArg Cartesian.Raising.family h) := by
  cases h
  apply Iso.ext
  rfl
theorem targetIso_eq (Ξ : Presheaf.Context.{0}) :
    targetIso G Ξ = eqToIso (congrArg Cartesian.Raising.family
      (Cartesian.LocalFamily.decode_code_eq (Cartesian.GroupNerve.localFamily G (Cartesian.restrict Ξ)))) := by
  unfold targetIso Cartesian.GroupNerve.decodedIso
  rw [cartesian_decodeIso_eq]
  exact cartesian_raising_eqToIso _
set_option backward.isDefEq.respectTransparency false in
theorem targetDecoder_eq : targetDecoder G σ = RebuiltPointSubstitution.targetDecoder G σ := by
  unfold targetDecoder
  rw [targetIso_eq, targetIso_eq, whisker_eqToIso, conjugate_eqToIso]
  rfl
theorem conjugate_of_square {C : Type*} [Category C] {A B : C} (i : A ≅ B)
    {f : A ⟶ A} {g : B ⟶ B} (h : f ≫ i.hom = i.hom ≫ g) :
    i.inv ≫ f ≫ i.hom = g := by
  rw [h, Iso.inv_hom_id_assoc]
theorem sourceConjugate (e : G ≃* G) :
    (sourceDecoder G σ).inv ≫ Functor.whiskerLeft (Presheaf.raisedSub σ).mapElements
      (Examples.RestrictedGroupNerveComparison.sourceAut G Γ e).hom ≫ (sourceDecoder G σ).hom =
      (Examples.RestrictedGroupNerveComparison.sourceAut G Δ e).hom :=
  conjugate_of_square _ (sourceAut G σ e)
noncomputable def sourceWitness (e : G ≃* G)
    (E : Presheaf.HomotopyEquivalence (Examples.RestrictedGroupNerveComparison.sourceAut G Γ e).hom) :
    Presheaf.HomotopyEquivalence (Examples.RestrictedGroupNerveComparison.sourceAut G Δ e).hom :=
  (congrArg Presheaf.HomotopyEquivalence (sourceConjugate G σ e)).mp
    ((E.reindex (Presheaf.raisedSub σ)).conjugateIso (sourceDecoder G σ).symm (sourceDecoder G σ))
theorem sourcePreservation (e : G ≃* G) (g : G) :
    Presheaf.pathApp (Presheaf.homogeneousPathMap (sourceDecoder G σ).hom
      (Presheaf.homogeneousReindex (Pointed.sourcePreservationTerm G Γ e g) (Presheaf.raisedSub σ))) =
      Presheaf.pathApp (Pointed.sourcePreservationTerm G Δ e g) := by
  apply Presheaf.Term.ext
  intro x
  let y := (Presheaf.projection (Presheaf.interval (Presheaf.raisedContext Δ))).mapElements.obj x
  exact congrArg ((sourceIso G Δ).inv.app y)
    ((sourceIso G Γ).inv_hom_id_app_apply ((Presheaf.raisedSub σ).mapElements.obj y) _)
theorem targetConjugate (e : G ≃* G) :
    (targetDecoder G σ).inv ≫
      Functor.whiskerLeft (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements
      (Examples.RestrictedGroupNerveComparison.targetAut G Γ e).hom ≫ (targetDecoder G σ).hom =
      (Examples.RestrictedGroupNerveComparison.targetAut G Δ e).hom :=
  conjugate_of_square _ (targetAut G σ e)
noncomputable def targetWitness (e : G ≃* G)
    (E : Cartesian.HomotopyEquivalence (Examples.RestrictedGroupNerveComparison.targetAut G Γ e).hom) :
    Cartesian.HomotopyEquivalence (Examples.RestrictedGroupNerveComparison.targetAut G Δ e).hom :=
  (congrArg Cartesian.HomotopyEquivalence (targetConjugate G σ e)).mp
    ((E.reindex (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ))).conjugateIso
      (targetDecoder G σ).symm (targetDecoder G σ))
theorem targetPreservation (e : G ≃* G) (g : G) :
    Cartesian.pathApp (Cartesian.homogeneousPathMap (targetDecoder G σ).hom
      (Cartesian.homogeneousReindex (Pointed.targetPreservationTerm G Γ e g)
        (Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)))) =
      Cartesian.pathApp (Pointed.targetPreservationTerm G Δ e g) := by
  apply Cartesian.Term.ext
  intro x
  let y := (Cartesian.projection (Cartesian.interval (Cartesian.raisedContext (Cartesian.restrict Δ)))).mapElements.obj x
  exact congrArg ((targetIso G Δ).inv.app y)
    ((targetIso G Γ).inv_hom_id_app_apply
      ((Cartesian.raisedSub (Functor.whiskerLeft Cartesian.inclusion.op σ)).mapElements.obj y) _)
end Examples.RestrictedGroupNerveComparison.RebuiltRepresentation

namespace Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0}) (e : G ≃* G)
    (E : Presheaf.HomotopyEquivalence (Examples.RestrictedGroupNerveComparison.sourceAut G Γ e).hom) (g : G)
noncomputable def selectedLeftSquare := leftSquare G Γ (Pointed.sourceStructured G Γ e E g)
noncomputable def selectedRightMate := rightMate G Γ (Pointed.sourceStructuredPath G Γ e E g)
noncomputable def selectedTargetTriangle := targetRightTriangle G Γ (Pointed.sourceStructuredPath G Γ e E g)
end Examples.RestrictedGroupNerveComparison.StructuredRecoveryAlignment

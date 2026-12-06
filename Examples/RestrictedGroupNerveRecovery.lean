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

namespace SquareKit.Cubical.Presheaf.OriginalRecoveryEvaluation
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
end SquareKit.Cubical.Presheaf.OriginalRecoveryEvaluation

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

namespace SquareKit.Cubical.Presheaf.OtherChosenTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} {f : A ⟶ B}
    (E : HomotopyEquivalence f) (FA : Filling A) (hFA : FA.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (H : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (b : Term B)
noncomputable def named : Term (homogeneousPath
    (homogeneousPath A (Term.map g (Term.map f (Term.map g b))) (Term.map g b))
    (homogeneousPathMap g (OriginalRecoveryEvaluation.rightValue f g H b))
    (OriginalRecoveryEvaluation.leftValue f g (E.chosenLeftInverse FA hFA g H) (Term.map g b))) :=
  comparison E FA hFA FB hFB g H b
end SquareKit.Cubical.Presheaf.OtherChosenTriangle

namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))

theorem selectedLeft_eq :
    (explicitEquivalence D a s b t).chosenLeftInverse
      (domainFilling D a b s t).1 (domainFilling D a b s t).2
      (explicitInverse D a s b t) (explicitRightInverse D a s b t) =
      explicitLeftInverse D a s b t := by
  unfold domainFilling explicitLeftInverse StructuredIdentity.TotalRecovery.leftInverse
  rfl
theorem otherLeft (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :
    OriginalRecoveryEvaluation.leftValue (explicitMap D a s b t) (explicitInverse D a s b t)
      ((explicitEquivalence D a s b t).chosenLeftInverse
        (domainFilling D a b s t).1 (domainFilling D a b s t).2
        (explicitInverse D a s b t) (explicitRightInverse D a s b t))
      (Term.map (explicitInverse D a s b t) p) =
      explicitLeftInverseAt D a s b t (Term.map (explicitInverse D a s b t) p) := by
  exact (congrArg (fun H => OriginalRecoveryEvaluation.leftValue
    (explicitMap D a s b t) (explicitInverse D a s b t) H
    (Term.map (explicitInverse D a s b t) p)) (selectedLeft_eq D a b s t)).trans
      (OriginalRecoveryEvaluation.left D a b s t (Term.map (explicitInverse D a s b t) p))

noncomputable def otherTriangleNamed
    (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :
    Term (homogeneousPath
      (homogeneousPath (StructureIdentity.Native.equivalences D s t)
        (Term.map (explicitInverse D a s b t) (Term.map (explicitMap D a s b t)
          (Term.map (explicitInverse D a s b t) p))) (Term.map (explicitInverse D a s b t) p))
      (homogeneousPathMap (explicitInverse D a s b t) (explicitRightInverseAt D a s b t p))
      (explicitLeftInverseAt D a s b t (Term.map (explicitInverse D a s b t) p))) := by
  let T := OtherChosenTriangle.named
    (A := StructureIdentity.Native.equivalences D s t)
    (B := homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))
    (f := explicitMap D a s b t) (explicitEquivalence D a s b t)
    (domainFilling D a b s t).1 (domainFilling D a b s t).2
    (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
    (explicitInverse D a s b t) (explicitRightInverse D a s b t) p
  exact Term.map (OriginalSquareRectification.endpointIso
    (congrArg (homogeneousPathMap (explicitInverse D a s b t))
      (OriginalRecoveryEvaluation.right D a b s t p)) (otherLeft D a b s t p)).hom T
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle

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

namespace Examples.RestrictedGroupNerveComparison.PointedCarrierSubstitution
open CategoryTheory SquareKit.Cubical.Presheaf
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (liftedDecode a)) (t : Term (liftedDecode b)) (σ : Δ ⟶ Γ)
noncomputable def reindexPath
    (p : Term (homogeneousPath (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier b t))) :=
  Term.map (OriginalSquareRectification.endpointIso
    (objectOf_reindex .carrier a s σ) (objectOf_reindex .carrier b t σ)).hom
    (homogeneousPathMap (objectsReindexIso .carrier σ).hom (homogeneousReindex p σ))
theorem carrier_reindex
    (p : Term (homogeneousPath (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier b t))) :
    Pointed.GenericField.carrierPath (σ ≫ a) (σ ≫ b) (s.reindex σ) (t.reindex σ)
      (reindexPath a b s t σ p) =
      homogeneousReindex (Pointed.GenericField.carrierPath a b s t p) σ := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
variable (f : liftedDecode a ⟶ liftedDecode b) (E : HomotopyEquivalence f)
    (P : Term (homogeneousPath (liftedDecode b) (Term.map f s) t))
theorem ua_record (R : Σ f : liftedDecode a ⟶ liftedDecode b, HomotopyEquivalence f)
    (h : R = ⟨f,E⟩) : NativeUnivalence.ua a b R.1 R.2 = NativeUnivalence.ua a b f E := by
  cases h
  rfl
theorem carrier_structured :
    Pointed.GenericField.carrierPath a b s t (Pointed.GenericField.structuredPath a b s t f E P) =
      NativeUnivalence.ua a b f E := by
  exact (Pointed.GenericField.carrier_record a b s t (Pointed.GenericField.structured a b s t f E P)).trans
    (ua_record a b f E _ (Pointed.GenericField.structured_record a b s t f E P))
theorem selected_carrier :
    Pointed.GenericField.carrierPath (σ ≫ a) (σ ≫ b) (s.reindex σ) (t.reindex σ)
      (reindexPath a b s t σ (Pointed.GenericField.structuredPath a b s t f E P)) =
      NativeUnivalence.ua (σ ≫ a) (σ ≫ b) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) := by
  rw [carrier_reindex, carrier_structured]
  exact NativeUnivalence.ua_reindex a b f E σ
end Examples.RestrictedGroupNerveComparison.PointedCarrierSubstitution

namespace SquareKit.Cubical.Presheaf.RecoverySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Ξ : Context.{u}} {A : Family Γ}
theorem contractAt_reindex (a : Term A)
    (extend : ∀ {Δ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Cofibration Δ),
      PartialSection (reindex A ρ) φ → Term (reindex A ρ))
    (boundary : ∀ {Δ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Cofibration Δ)
      (z : PartialSection (reindex A ρ) φ) (x : Δ.Elements) (hx : φ.Full x),
      (extend ρ φ z).val x = z.val x hx)
    (uniform : ∀ {Δ Θ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Cofibration Δ)
      (z : PartialSection (reindex A ρ) φ) (τ : Θ ⟶ Δ),
      extend (τ ≫ ρ) (φ.reindex τ) (z.reindex τ) = (extend ρ φ z).reindex τ)
    (σ : Ξ ⟶ Γ) :
    (contractAt a extend boundary).reindex σ =
      contractAt (a.reindex σ) (fun ρ φ z => extend (ρ ≫ σ) φ z)
        (fun ρ φ z x hx => boundary (ρ ≫ σ) φ z x hx) := by
  apply HomotopyContractible.ext
  · rfl
  apply heq_of_pathApp_eq
  let τ := liftSub A σ
  let p := projection (interval (total A)) ≫ projection A
  let φ := (intervalFace (total A) false).join (intervalFace (total A) true)
  let b := endpointBoundary (reindex A p) (a.reindex (projection A)) (generic A)
  have hb := endpointBoundary_reindex (reindex A p) (a.reindex (projection A)) (generic A) τ
  exact (uniform p φ b (liftSub (interval (total A)) τ)).symm.trans
    (congrArg (extend (projection (interval (total (reindex A σ))) ≫ projection (reindex A σ) ≫ σ)
      ((intervalFace (total (reindex A σ)) false).join (intervalFace (total (reindex A σ)) true))) hb)
theorem pathTo_reindex (c : HomotopyContractible A) (b : Term A) (σ : Ξ ⟶ Γ) :
    homogeneousReindex (c.pathTo b) σ = (c.reindex σ).pathTo (b.reindex σ) := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
theorem filling_reindex_comp {Δ Θ : Context.{u}} (F : Filling A) (ρ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    (F.reindex ρ).reindex τ = F.reindex (τ ≫ ρ) := by
  apply Filling.ext
  intros
  rfl
theorem pathOfContractible_reindex (c : HomotopyContractible A) (F : Filling A)
    (hF : F.Lawful) (a b : Term A) (σ : Ξ ⟶ Γ) :
    homogeneousReindex (HomotopyLevels.pathOfContractible c F hF a b) σ =
      HomotopyLevels.pathOfContractible (c.reindex σ) (F.reindex σ) (hF.reindex σ)
        (a.reindex σ) (b.reindex σ) := by
  have hu : ∀ {Δ Θ : Context.{u}} (ρ : Δ ⟶ Γ) (φ : Cofibration Δ)
      (z : PartialSection (reindex A ρ) φ) (τ : Θ ⟶ Δ),
      (c.reindex (τ ≫ ρ)).extend (F.reindex (τ ≫ ρ)) (z.reindex τ) =
        ((c.reindex ρ).extend (F.reindex ρ) z).reindex τ := by
    intro Δ Θ ρ φ z τ
    simpa only [HomotopyContractible.reindex_comp, filling_reindex_comp] using
      (c.reindex ρ).extend_reindex (F.reindex ρ) (hF.reindex ρ) z τ
  have hc := contractAt_reindex a
    (fun ρ _ z => (c.reindex ρ).extend (F.reindex ρ) z)
    (fun ρ _ z => (c.reindex ρ).extend_boundary (F.reindex ρ) (hF.reindex ρ) z) hu σ
  unfold HomotopyLevels.pathOfContractible
  rw [pathTo_reindex]
  apply pathApp_injective
  have h := congrArg (fun d : HomotopyContractible (reindex A σ) =>
    pathApp (d.pathTo (b.reindex σ))) hc
  have hd :
      contractAt (a.reindex σ)
        (fun ρ _ z => (c.reindex (ρ ≫ σ)).extend (F.reindex (ρ ≫ σ)) z)
        (fun ρ _ z => (c.reindex (ρ ≫ σ)).extend_boundary (F.reindex (ρ ≫ σ)) (hF.reindex (ρ ≫ σ)) z) =
      contractAt (a.reindex σ)
        (fun ρ _ z => ((c.reindex σ).reindex ρ).extend ((F.reindex σ).reindex ρ) z)
        (fun ρ _ z => ((c.reindex σ).reindex ρ).extend_boundary ((F.reindex σ).reindex ρ) ((hF.reindex σ).reindex ρ) z) := by
    congr 1
  exact h.trans (congrArg (fun d : HomotopyContractible (reindex A σ) =>
    pathApp (d.pathTo (b.reindex σ))) hd)
end SquareKit.Cubical.Presheaf.RecoverySubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryIdentitySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ Δ : Context.{u}} (A : Family Γ) (a : Term A)
    (R : Family (total A)) (r : Term (reindex R (pair (𝟙 Γ) a)))
    (FR : Filling R) (hFR : FR.Lawful) (σ : Δ ⟶ Γ)
def pathsIso : reindex (IdentitySystem.paths A a) (liftSub A σ) ≅
    IdentitySystem.paths (reindex A σ) (a.reindex σ) :=
  homogeneousReindexIso (reindex A (projection A)) (a.reindex (projection A)) (generic A) (liftSub A σ)
def point : Term (reindex (reindex R (liftSub A σ)) (pair (𝟙 Δ) (a.reindex σ))) := r.reindex σ
def oldSub := liftSub (IdentitySystem.paths A a) (liftSub A σ)
def newSub : total (reindex (IdentitySystem.paths A a) (liftSub A σ)) ⟶
    total (IdentitySystem.paths (reindex A σ) (a.reindex σ)) :=
  pair (projection (reindex (IdentitySystem.paths A a) (liftSub A σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex (IdentitySystem.paths A a) (liftSub A σ))).mapElements
      (pathsIso A a σ).hom) (generic (reindex (IdentitySystem.paths A a) (liftSub A σ))))
theorem evaluation_reindex :
    liftSub (interval (total (IdentitySystem.paths A a))) (oldSub A a σ) ≫ IdentitySystem.evaluation A a =
      liftSub (interval (total (IdentitySystem.paths (reindex A σ) (a.reindex σ)))) (newSub A a σ) ≫
        IdentitySystem.evaluation (reindex A σ) (a.reindex σ) ≫ liftSub A σ := by
  rfl
theorem cap_val_heq (x : (total (IdentitySystem.paths A a)).Elements) :
    HEq ((IdentitySystem.cap A a R r).val x)
      (r.val ((IdentitySystem.base A a).mapElements.obj x)) :=
  Term.convert_val_heq _ _ _
theorem map_val_heq (x : (total A).Elements) (p : (IdentitySystem.paths A a).obj x) :
    HEq ((IdentitySystem.map A a R r FR).app x p)
      ((IdentitySystem.line A a R r FR).val
        ((endpointSub _ true).mapElements.obj (extendObj (IdentitySystem.paths A a) x p))) :=
  Term.convert_val_heq _ _ _
include hFR in
theorem map_reindex :
    Functor.whiskerLeft (liftSub A σ).mapElements (IdentitySystem.map A a R r FR) =
      (pathsIso A a σ).hom ≫ IdentitySystem.map (reindex A σ) (a.reindex σ)
        (reindex R (liftSub A σ)) (point A a R r σ) (FR.reindex (liftSub A σ)) := by
  have ho := hFR.uniform (IdentitySystem.evaluation A a) (Cofibration.bot _)
    (OpenBox.empty (reindex R (IdentitySystem.evaluation A a)) (IdentitySystem.cap A a R r)) (oldSub A a σ)
  have hn := (hFR.reindex (liftSub A σ)).uniform
    (IdentitySystem.evaluation (reindex A σ) (a.reindex σ)) (Cofibration.bot _)
    (OpenBox.empty (reindex (reindex R (liftSub A σ)) (IdentitySystem.evaluation (reindex A σ) (a.reindex σ))) (IdentitySystem.cap (reindex A σ) (a.reindex σ)
      (reindex R (liftSub A σ)) (point A a R r σ))) (newSub A a σ)
  have hb :
      (OpenBox.empty (reindex R (IdentitySystem.evaluation A a)) (IdentitySystem.cap A a R r)).reindex (oldSub A a σ) =
      (OpenBox.empty (reindex (reindex R (liftSub A σ)) (IdentitySystem.evaluation (reindex A σ) (a.reindex σ))) (IdentitySystem.cap (reindex A σ) (a.reindex σ)
        (reindex R (liftSub A σ)) (point A a R r σ))).reindex (newSub A a σ) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact (Bool.false_ne_true hx).elim
    · apply Term.ext
      intro x
      apply eq_of_heq
      exact (cap_val_heq A a R r ((oldSub A a σ).mapElements.obj x)).trans
        (cap_val_heq (reindex A σ) (a.reindex σ) (reindex R (liftSub A σ))
          (point A a R r σ) ((newSub A a σ).mapElements.obj x)).symm
  have hf := congrArg (FR.fill
    (liftSub (interval (total (IdentitySystem.paths A a))) (oldSub A a σ) ≫ IdentitySystem.evaluation A a)
    (Cofibration.bot _)) hb
  have h := ho.symm.trans (hf.trans hn)
  ext x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj
    (extendObj (reindex (IdentitySystem.paths A a) (liftSub A σ)) x p))) h
  apply eq_of_heq
  apply (map_val_heq A a R r FR ((liftSub A σ).mapElements.obj x) p).trans
  exact (heq_of_eq hv).trans
    (map_val_heq (reindex A σ) (a.reindex σ) (reindex R (liftSub A σ))
      (point A a R r σ) (FR.reindex (liftSub A σ)) x ((pathsIso A a σ).hom.app x p)).symm
end SquareKit.Cubical.Presheaf.RecoveryIdentitySubstitution

namespace SquareKit.Cubical.Presheaf.RecoverySectionSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ}
theorem map_reindex {B : Family Γ} (f : A ⟶ B) (a : Term A) (σ : Δ ⟶ Γ) :
    (Term.map f a).reindex σ = Term.map (Functor.whiskerLeft σ.mapElements f) (a.reindex σ) := rfl
theorem map_comp {B C : Family Γ} (f : A ⟶ B) (g : B ⟶ C) (a : Term A) :
    Term.map (f ≫ g) a = Term.map g (Term.map f a) := rfl
theorem extendSection_reindex (c : HomotopyContractible A) (a : Term A)
    (Q : Family (total A)) (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    (extendSection c a Q q FA hFA FQ).reindex (liftSub A σ) =
      extendSection (c.reindex σ) (a.reindex σ) (reindex Q (liftSub A σ))
        (RecoveryIdentitySubstitution.point A a Q q σ)
        (FA.reindex σ) (hFA.reindex σ) (FQ.reindex (liftSub A σ)) := by
  unfold extendSection
  dsimp only
  rw [map_reindex, RecoveryIdentitySubstitution.map_reindex A a Q q FQ hFQ σ]
  rw [map_comp]
  have hp := RecoverySubstitution.pathOfContractible_reindex
    (c.reindex (projection A)) (FA.reindex (projection A)) (hFA.reindex (projection A))
    (a.reindex (projection A)) (generic A) (liftSub A σ)
  exact congrArg (Term.map _) hp
end SquareKit.Cubical.Presheaf.RecoverySectionSubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryMotiveTransport
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A)
    {R Q : Family (total A)} (e : R ≅ Q) (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R)
def point := Term.map (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements e.hom) r
theorem app_heq {C D : Family Γ} (f : C ⟶ D) {x y : Γ.Elements}
    (h : x = y) {c : C.obj x} {d : C.obj y} (hc : HEq c d) :
    HEq (f.app x c) (f.app y d) := by
  cases h
  cases hc
  rfl
theorem map_transport :
    IdentitySystem.map A a R r FR ≫ e.hom =
      IdentitySystem.map A a Q (point A a e r) (FR.transport e) := by
  have hb :
      (OpenBox.empty (reindex Q (IdentitySystem.evaluation A a))
        (IdentitySystem.cap A a Q (point A a e r))).map
        (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements e.inv) =
      OpenBox.empty (reindex R (IdentitySystem.evaluation A a)) (IdentitySystem.cap A a R r) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact (Bool.false_ne_true hx).elim
    · apply Term.ext
      intro x
      have hn := RecoveryIdentitySubstitution.cap_val_heq A a Q (point A a e r) x
      have ho := RecoveryIdentitySubstitution.cap_val_heq A a R r x
      have hx := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
        k.mapElements.obj x) (IdentitySystem.evaluation_zero A a)
      apply eq_of_heq
      exact (app_heq e.inv hx hn).trans ((heq_of_eq (e.hom_inv_id_app_apply _ _)).trans ho.symm)
  have hl : IdentitySystem.line A a Q (point A a e r) (FR.transport e) =
      Term.map (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements e.hom)
        (IdentitySystem.line A a R r FR) := by
    dsimp only [IdentitySystem.line, Filling.transport]
    rw [hb]
  ext x p
  let z := extendObj (IdentitySystem.paths A a) x p
  have hy := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
    k.mapElements.obj z) (IdentitySystem.evaluation_one A a)
  have hm := RecoveryIdentitySubstitution.map_val_heq A a R r FR x p
  have hn := RecoveryIdentitySubstitution.map_val_heq A a Q (point A a e r) (FR.transport e) x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj z)) hl
  apply eq_of_heq
  exact (app_heq e.hom hy.symm hm).trans ((heq_of_eq hv.symm).trans hn.symm)
theorem extendSection_transport (c : HomotopyContractible A) (FA : Filling A) (hFA : FA.Lawful) :
    Term.map e.hom (UaComparison.extendSection c a R r FA hFA FR) =
      UaComparison.extendSection c a Q (point A a e r) FA hFA (FR.transport e) := by
  unfold UaComparison.extendSection
  change Term.map (IdentitySystem.map A a R r FR ≫ e.hom) _ = _
  rw [map_transport]
end SquareKit.Cubical.Presheaf.RecoveryMotiveTransport

namespace SquareKit.Cubical.Presheaf.RecoveryMotiveNaturality
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a : Term A)
    {R Q : Family (total A)} (f : R ⟶ Q) (r : Term (reindex R (pair (𝟙 Γ) a)))
    (FR : Filling R) (FQ : Filling Q)
def point := Term.map (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements f) r
theorem app_heq {C D : Family Γ} (f : C ⟶ D) {x y : Γ.Elements}
    (h : x = y) {c : C.obj x} {d : C.obj y} (hc : HEq c d) :
    HEq (f.app x c) (f.app y d) := by
  cases h
  cases hc
  rfl

theorem map_naturality
    (hf : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total A) (φ : Cofibration Δ)
      (b : OpenBox (reindex R p) φ),
      Term.map (Functor.whiskerLeft p.mapElements f) (FR.fill p φ b) =
        FQ.fill p φ (b.map (Functor.whiskerLeft p.mapElements f))) :
    IdentitySystem.map A a R r FR ≫ f = IdentitySystem.map A a Q (point A a f r) FQ := by
  have hb :
      (OpenBox.empty (reindex R (IdentitySystem.evaluation A a)) (IdentitySystem.cap A a R r)).map
        (Functor.whiskerLeft (IdentitySystem.evaluation A a).mapElements f) =
      OpenBox.empty (reindex Q (IdentitySystem.evaluation A a)) (IdentitySystem.cap A a Q (point A a f r)) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      exact (Bool.false_ne_true hx).elim
    · apply Term.ext
      intro x
      have hs := RecoveryIdentitySubstitution.cap_val_heq A a R r x
      have ht := RecoveryIdentitySubstitution.cap_val_heq A a Q (point A a f r) x
      have hx := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
        k.mapElements.obj x) (IdentitySystem.evaluation_zero A a)
      apply eq_of_heq
      exact (app_heq f hx hs).trans ht.symm
  have hl := hf (IdentitySystem.evaluation A a) (Cofibration.bot _)
    (OpenBox.empty _ (IdentitySystem.cap A a R r))
  rw [hb] at hl
  ext x p
  let z := extendObj (IdentitySystem.paths A a) x p
  have hy := congrArg (fun k : total (IdentitySystem.paths A a) ⟶ total A =>
    k.mapElements.obj z) (IdentitySystem.evaluation_one A a)
  have hs := RecoveryIdentitySubstitution.map_val_heq A a R r FR x p
  have ht := RecoveryIdentitySubstitution.map_val_heq A a Q (point A a f r) FQ x p
  have hv := congrArg (fun t => t.val ((endpointSub _ true).mapElements.obj z)) hl
  apply eq_of_heq
  exact (app_heq f hy.symm hs).trans ((heq_of_eq hv).trans ht.symm)
theorem extendSection_naturality
    (hf : ∀ {Δ : Context.{u}} (p : total (interval Δ) ⟶ total A) (φ : Cofibration Δ)
      (b : OpenBox (reindex R p) φ),
      Term.map (Functor.whiskerLeft p.mapElements f) (FR.fill p φ b) =
        FQ.fill p φ (b.map (Functor.whiskerLeft p.mapElements f)))
    (c : HomotopyContractible A) (FA : Filling A) (hFA : FA.Lawful) :
    Term.map f (UaComparison.extendSection c a R r FA hFA FR) =
      UaComparison.extendSection c a Q (point A a f r) FA hFA FQ := by
  unfold UaComparison.extendSection
  change Term.map (IdentitySystem.map A a R r FR ≫ f) _ = _
  rw [map_naturality A a f r FR FQ hf]
end SquareKit.Cubical.Presheaf.RecoveryMotiveNaturality

namespace SquareKit.Cubical.Presheaf.RecoverySigmaProjection
set_option backward.isDefEq.respectTransparency false
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}}
def first (X : Family Γ) (Y : Family (total X)) : sigma X Y ⟶ X where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl
theorem fill_first {X : Family Γ} {Y : Family (total X)}
    (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y)
    {Δ : Context.{u}} (p : total (interval Δ) ⟶ Γ) (φ : Cofibration Δ)
    (b : OpenBox (reindex (sigma X Y) p) φ) :
    Term.map (Functor.whiskerLeft p.mapElements (first X Y)) ((sigmaFilling FX hFX FY).fill p φ b) =
      FX.fill p φ (b.map (Functor.whiskerLeft p.mapElements (first X Y))) := rfl
theorem extendSection_first {A : Family Γ} (c : HomotopyContractible A) (a : Term A)
    (X : Family (total A)) (Y : Family (total X))
    (r : Term (reindex (sigma X Y) (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y) :
    Term.map (first X Y) (UaComparison.extendSection c a (sigma X Y) r FA hFA (sigmaFilling FX hFX FY)) =
      UaComparison.extendSection c a X (RecoveryMotiveNaturality.point A a (first X Y) r) FA hFA FX :=
  RecoveryMotiveNaturality.extendSection_naturality A a (first X Y) r (sigmaFilling FX hFX FY) FX
    (fill_first FX hFX FY) c FA hFA
end SquareKit.Cubical.Presheaf.RecoverySigmaProjection

namespace SquareKit.Cubical.Presheaf.RecoveryMapFamilySubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ}
def mapsIso (σ : Δ ⟶ Γ) : reindex (maps A B) σ ≅ maps (reindex A σ) (reindex B σ) :=
  piReindexIso A (reindex B (projection A)) σ
theorem mapsFilling_reindex (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (σ : Δ ⟶ Γ) :
    ((mapsFilling FA hFA FB).reindex σ).transport (mapsIso σ) =
      mapsFilling (FA.reindex σ) (hFA.reindex σ) (FB.reindex σ) := by
  exact piFilling_reindex_iso FA hFA (FB.reindex (projection A)) σ
theorem mapSections_baseChange {Θ : Context.{u}} (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
    (f : reindex A (τ ≫ σ) ⟶ reindex B (τ ≫ σ)) :
    Term.map (Functor.whiskerLeft τ.mapElements (mapsIso (A := A) (B := B) σ).hom)
      (mapReindexSections A B (τ ≫ σ) f) =
      mapReindexSections (reindex A σ) (reindex B σ) τ f := by
  apply Term.map_injective_of_iso (piReindexIso (reindex A σ)
    (reindex (reindex B σ) (projection (reindex A σ))) τ)
  have h1 := Term.map_iso_roundtrip (piReindexIso A (reindex B (projection A)) (τ ≫ σ)).symm (encodeMap f)
  have h2 := Term.map_iso_roundtrip (piReindexIso (reindex A σ)
    (reindex (reindex B σ) (projection (reindex A σ))) τ).symm (encodeMap f)
  exact h1.trans h2.symm
end SquareKit.Cubical.Presheaf.RecoveryMapFamilySubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryPiNaturality
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies FunctionComposition
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {B C : Family (total A)}
    (F : Filling A) (hF : F.Lawful) (G : Composition B) (H : Composition C) (η : B ⟶ C)
    (hc : ∀ {Θ : Context.{u}} (p : total (interval Θ) ⟶ total A) (φ : Cofibration Θ)
      (b : OpenBox (reindex B p) φ),
      H.comp p φ (b.map (Functor.whiskerLeft p.mapElements η)) =
        Term.map (Functor.whiskerLeft (endpointSub Θ true ≫ p).mapElements η) (G.comp p φ b))
include hc in
theorem body_map (p : total (interval Δ) ⟶ Γ) (φ : Cofibration Δ)
    (b : OpenBox (reindex (pi A B) p) φ) :
    body F hF H p φ (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η))) =
      Term.map (Functor.whiskerLeft (liftSub A (endpointSub Δ true ≫ p)).mapElements η)
        (body F hF G p φ b) := by
  have hb :
      OpenBox.applyAlong p φ (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η)))
        (projection (reindex A (endpointSub Δ true ≫ p))) (argument F p) =
      (OpenBox.applyAlong p φ b (projection (reindex A (endpointSub Δ true ≫ p))) (argument F p)).map
        (Functor.whiskerLeft (pair (argumentPath p) (argument F p)).mapElements η) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      rfl
    · apply Term.ext
      intro x
      rfl
  unfold body bodyAlong
  rw [Term.map_convert_sub η (argument_pair_one F hF p)]
  congr 1
  rw [hb]
  exact hc _ _ _
include hc in
theorem comp_map (p : total (interval Δ) ⟶ Γ) (φ : Cofibration Δ)
    (b : OpenBox (reindex (pi A B) p) φ) :
    comp F hF H p φ (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η))) =
      Term.map (Functor.whiskerLeft (endpointSub Δ true ≫ p).mapElements (piSecondMap A η))
        (comp F hF G p φ b) := by
  apply Term.map_injective_of_iso (piReindexIso A C (endpointSub Δ true ≫ p))
  change Term.map (piReindex A C (endpointSub Δ true ≫ p)) _ = _
  rw [comp_normalize, body_map F hF G H η hc]
  have h := congrArg (Term.map (piSecondMap (reindex A (endpointSub Δ true ≫ p))
    (Functor.whiskerLeft (liftSub A (endpointSub Δ true ≫ p)).mapElements η)))
    (comp_normalize F hF G p φ b)
  exact h.symm
theorem fill_map (GB : Filling B) (HC : Filling C)
    (hf : ∀ {Θ : Context.{u}} (p : total (interval Θ) ⟶ total A) (φ : Cofibration Θ)
      (b : OpenBox (reindex B p) φ),
      HC.fill p φ (b.map (Functor.whiskerLeft p.mapElements η)) =
        Term.map (Functor.whiskerLeft p.mapElements η) (GB.fill p φ b))
    (p : total (interval Δ) ⟶ Γ) (φ : Cofibration Δ)
    (b : OpenBox (reindex (pi A B) p) φ) :
    (piFilling F hF HC).fill p φ (b.map (Functor.whiskerLeft p.mapElements (piSecondMap A η))) =
      Term.map (Functor.whiskerLeft p.mapElements (piSecondMap A η)) ((piFilling F hF GB).fill p φ b) := by
  apply Composition.fill_map (piComposition F hF GB.toComposition)
    (piComposition F hF HC.toComposition) (piSecondMap A η) _ p φ b
  intro Θ q ψ box
  apply comp_map F hF GB.toComposition HC.toComposition η
  intro Ω k χ z
  exact congrArg (fun t => t.reindex (endpointSub Ω true)) (hf k χ z)
theorem piFilling_transportSecond (GB : Filling B) (i : B ≅ C) :
    (piFilling F hF GB).transport (piSecondIso A i) = piFilling F hF (GB.transport i) := by
  apply Filling.transport_eq
  intro Θ p φ b
  apply fill_map F hF i.hom GB (GB.transport i) _ p φ b
  intro Ω q ψ z
  change Term.map (Functor.whiskerLeft q.mapElements i.hom)
    (GB.fill q ψ ((z.map (Functor.whiskerLeft q.mapElements i.hom)).map
      (Functor.whiskerLeft q.mapElements i.inv))) = _
  exact congrArg (fun box => Term.map (Functor.whiskerLeft q.mapElements i.hom) (GB.fill q ψ box))
    (OpenBox.map_iso_roundtrip (Functor.isoWhiskerLeft q.mapElements i).symm z)
end SquareKit.Cubical.Presheaf.RecoveryPiNaturality

namespace SquareKit.Cubical.Presheaf.RecoveryPiMapsSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} (T : Family Γ) (R Q : Family (total T)) (σ : Δ ⟶ Γ)
def comparison : reindex (pi T (maps R Q)) σ ≅
    pi (reindex T σ) (maps (reindex R (liftSub T σ)) (reindex Q (liftSub T σ))) :=
  piReindexIso T (maps R Q) σ ≪≫
    piSecondIso (reindex T σ) (RecoveryMapFamilySubstitution.mapsIso (liftSub T σ))
theorem filling (FT : Filling T) (hFT : FT.Lawful) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) :
    ((piFilling FT hFT (mapsFilling FR hFR FQ)).reindex σ).transport (comparison T R Q σ) =
      piFilling (FT.reindex σ) (hFT.reindex σ)
        (mapsFilling (FR.reindex (liftSub T σ)) (hFR.reindex _) (FQ.reindex (liftSub T σ))) := by
  unfold comparison
  rw [← Filling.transport_trans, piFilling_reindex_iso, RecoveryPiNaturality.piFilling_transportSecond,
    RecoveryMapFamilySubstitution.mapsFilling_reindex]
end SquareKit.Cubical.Presheaf.RecoveryPiMapsSubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryEquivalenceMapPart
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem decoded_map (s : Term (equiv A B)) :
    ((equivSections A B).symm s).1 = (mapSections A B).symm (sigmaFst s) := rfl
theorem pi_projection_app (T : Family Γ) (X : Family (total T)) (Y : Family (total X))
    (s : Term (pi T (sigma X Y))) :
    app (Term.map (piSecondMap T (RecoverySigmaProjection.first X Y)) s) = sigmaFst (app s) := rfl
theorem extendPiSigma_first {D : Family Γ} (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (X : Family (total T)) (Y : Family (total X))
    (r : Term (reindex (pi T (sigma X Y)) (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FX : Filling X) (hFX : FX.Lawful) (FY : Filling Y) :
    Term.map (piSecondMap T (RecoverySigmaProjection.first X Y))
      (extendSection c a (pi T (sigma X Y)) r FD hFD (piFilling FT hFT (sigmaFilling FX hFX FY))) =
    extendSection c a (pi T X)
      (RecoveryMotiveNaturality.point D a (piSecondMap T (RecoverySigmaProjection.first X Y)) r)
      FD hFD (piFilling FT hFT FX) := by
  apply RecoveryMotiveNaturality.extendSection_naturality
  intro Δ p φ b
  exact (RecoveryPiNaturality.fill_map FT hFT (RecoverySigmaProjection.first X Y)
    (sigmaFilling FX hFX FY) FX
    (fun p φ b => (RecoverySigmaProjection.fill_first FX hFX FY p φ b).symm) p φ b).symm
noncomputable def seed {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f) : Term (reindex (pi T (equiv R Q)) (pair (𝟙 Γ) a)) :=
  Term.map (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).inv
    (lam (equivReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) ⟨f,E⟩))
noncomputable def mapSeed {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a))) :
    Term (reindex (pi T (maps R Q)) (pair (𝟙 Γ) a)) :=
  Term.map (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).inv
    (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f))
theorem seed_first {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f) :
    RecoveryMotiveNaturality.point D a
      (piSecondMap T (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q))))
      (seed a T R Q f E) = mapSeed a T R Q f := by
  apply Term.map_injective_of_iso (piReindexIso T (maps R Q) (pair (𝟙 Γ) a))
  change Term.map (piSecondMap (reindex T (pair (𝟙 Γ) a))
    (Functor.whiskerLeft (liftSub T (pair (𝟙 Γ) a)).mapElements
      (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q)))))
    (Term.map (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).hom (seed a T R Q f E)) = _
  have h1 := Term.map_iso_roundtrip (piReindexIso T (equiv R Q) (pair (𝟙 Γ) a)).symm
    (lam (equivReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) ⟨f,E⟩))
  have h2 := Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm
    (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f))
  exact (congrArg (Term.map (piSecondMap (reindex T (pair (𝟙 Γ) a))
    (Functor.whiskerLeft (liftSub T (pair (𝟙 Γ) a)).mapElements
      (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q)))))) h1).trans h2.symm
theorem equivalenceFromPoint_map {D : Family Γ} (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      (mapSections R Q).symm (app (extendSection c a (pi T (maps R Q))
        (RecoveryMotiveNaturality.point D a
          (piSecondMap T (RecoverySigmaProjection.first (maps R Q) (isEquiv (universalMap R Q))))
          (seed a T R Q f E)) FD hFD (piFilling FT hFT (mapsFilling FR hFR FQ)))) := by
  change ((equivSections R Q).symm (app (extendSection c a (pi T (equiv R Q))
    (seed a T R Q f E) FD hFD (piFilling FT hFT (equivFilling FR hFR FQ hFQ))))).1 = _
  rw [decoded_map]
  apply congrArg (mapSections R Q).symm
  have h := congrArg app (extendPiSigma_first c a T (maps R Q) (isEquiv (universalMap R Q))
    (seed a T R Q f E) FD hFD FT hFT (mapsFilling FR hFR FQ) (mapsFilling_lawful FR hFR FQ hFQ)
    (isEquivFilling (universalMap R Q) (FR.reindex (projection (maps R Q))) (hFR.reindex _)
      (FQ.reindex (projection (maps R Q))) (hFQ.reindex _)))
  exact (pi_projection_app T (maps R Q) (isEquiv (universalMap R Q)) _).symm.trans h
end SquareKit.Cubical.Presheaf.RecoveryEquivalenceMapPart

namespace SquareKit.Cubical.Presheaf.RecoveryMapSeedSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ} (a : Term D) (T : Family (total D))
    (R Q : Family (total T)) (σ : Δ ⟶ Γ)
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
theorem seed_normalize :
    Term.map (piReindex T (maps R Q) (σ ≫ pair (𝟙 Γ) a)) ((mapSeed a T R Q f).reindex σ) =
      lam ((mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f).reindex
        (liftSub (reindex T (pair (𝟙 Γ) a)) σ)) := by
  have h := congrArg (fun t => Term.map
    (piReindex (reindex T (pair (𝟙 Γ) a)) (reindex (maps R Q) (liftSub T (pair (𝟙 Γ) a))) σ)
    (t.reindex σ))
    (Term.map_iso_roundtrip (piReindexIso T (maps R Q) (pair (𝟙 Γ) a)).symm
      (lam (mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f)))
  exact h
theorem seed_reindex :
    Term.map (Functor.whiskerLeft (pair (A := reindex D σ) (𝟙 Δ) (a.reindex σ)).mapElements
      (RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)).hom)
      ((mapSeed a T R Q f).reindex σ) =
    mapSeed (a.reindex σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f) := by
  let δ := liftSub D σ
  let τ := liftSub T δ
  let ρ := pair (A := reindex D σ) (𝟙 Δ) (a.reindex σ)
  let ν := liftSub (reindex T δ) ρ
  let χ := liftSub (reindex T (pair (𝟙 Γ) a)) σ
  let f' := Functor.whiskerLeft χ.mapElements f
  let j := Functor.whiskerLeft ν.mapElements
    (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) τ).hom
  have hs : Term.map j ((mapReindexSections R Q (liftSub T (pair (𝟙 Γ) a)) f).reindex χ) =
      mapReindexSections (reindex R τ) (reindex Q τ) ν f' :=
    (congrArg (Term.map j) (mapReindexSections_comp R Q (liftSub T (pair (𝟙 Γ) a)) χ f).symm).trans
      (RecoveryMapFamilySubstitution.mapSections_baseChange τ ν f')
  apply Term.map_injective_of_iso (piReindexIso (reindex T δ) (maps (reindex R τ) (reindex Q τ)) ρ)
  have hn := congrArg (Term.map (piSecondMap (reindex (reindex T δ) ρ) j)) (seed_normalize a T R Q σ f)
  have ht := Term.map_iso_roundtrip
    (piReindexIso (reindex T δ) (maps (reindex R τ) (reindex Q τ)) ρ).symm
    (lam (mapReindexSections (reindex R τ) (reindex Q τ) ν f'))
  exact hn.trans ((congrArg lam hs).trans ht.symm)
end SquareKit.Cubical.Presheaf.RecoveryMapSeedSubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryMapExtensionSubstitution
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceMapPart
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ}
noncomputable def sectionOf (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) : Term (pi T (maps R Q)) :=
  extendSection c a (pi T (maps R Q)) (mapSeed a T R Q f) FD hFD (piFilling FT hFT (mapsFilling FR hFR FQ))
theorem section_reindex (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Term.map (RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)).hom
      ((sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ).reindex (liftSub D σ)) =
    sectionOf (c.reindex σ) (a.reindex σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _) (FQ.reindex (liftSub T (liftSub D σ))) := by
  let J := RecoveryPiMapsSubstitution.comparison T R Q (liftSub D σ)
  let F := piFilling FT hFT (mapsFilling FR hFR FQ)
  have hs := RecoverySectionSubstitution.extendSection_reindex c a (pi T (maps R Q))
    (mapSeed a T R Q f) FD hFD F (piFilling_lawful FT hFT _ (mapsFilling_lawful FR hFR FQ hFQ)) σ
  have ht := RecoveryMotiveTransport.extendSection_transport (reindex D σ) (a.reindex σ) J
    (RecoveryIdentitySubstitution.point D a (pi T (maps R Q)) (mapSeed a T R Q f) σ)
    (F.reindex (liftSub D σ)) (c.reindex σ) (FD.reindex σ) (hFD.reindex σ)
  have hf := RecoveryPiMapsSubstitution.filling T R Q (liftSub D σ) FT hFT FR hFR FQ
  have hp := RecoveryMapSeedSubstitution.seed_reindex a T R Q σ f
  unfold sectionOf
  exact (congrArg (Term.map J.hom) hs).trans (ht.trans (by
    rw [hf]
    exact congrArg (fun z => extendSection (c.reindex σ) (a.reindex σ) _ z
      (FD.reindex σ) (hFD.reindex σ) _) hp))
theorem decodeMap_reindex {X Y : Family Γ} (s : Term (maps X Y)) (σ : Δ ⟶ Γ) :
    EquivalenceFamilies.decodeMap (Term.map (RecoveryMapFamilySubstitution.mapsIso (A := X) (B := Y) σ).hom (s.reindex σ)) =
      Functor.whiskerLeft σ.mapElements (EquivalenceFamilies.decodeMap s) := rfl
noncomputable def mapOf (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) : R ⟶ Q :=
  EquivalenceFamilies.decodeMap (app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ))
theorem map_reindex (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (mapOf c a T R Q f FD hFD FT hFT FR hFR FQ) =
    mapOf (c.reindex σ) (a.reindex σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _) (FQ.reindex (liftSub T (liftSub D σ))) := by
  have hs := section_reindex c a T R Q f FD hFD FT hFT FR hFR FQ hFQ σ
  exact (decodeMap_reindex (app (sectionOf c a T R Q f FD hFD FT hFT FR hFR FQ))
    (liftSub T (liftSub D σ))).symm.trans (congrArg (fun s => EquivalenceFamilies.decodeMap (app s)) hs)
theorem actual_map (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) :
    (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      mapOf c a T R Q f FD hFD FT hFT FR hFR FQ := by
  rw [equivalenceFromPoint_map, seed_first]
  rfl
theorem actual_map_reindex (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
    (equivalenceFromPoint (c.reindex σ) (a.reindex σ) (reindex T (liftSub D σ))
      (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
      (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
      (E.reindex (liftSub (reindex T (pair (𝟙 Γ) a)) σ))
      (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
      (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
      (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)).1 := by
  rw [actual_map, actual_map]
  exact map_reindex c a T R Q f FD hFD FT hFT FR hFR FQ hFQ σ
end SquareKit.Cubical.Presheaf.RecoveryMapExtensionSubstitution

namespace SquareKit.Cubical.Presheaf.RecoveryCarrierBase
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native.SIP
universe u
theorem mapSigmaReindex {Γ Δ : Context.{u}} (X : Family Γ) (B : Family (total X))
    (σ : Δ ⟶ Γ) (C : Family (total (reindex X σ)))
    (m : reindex B (liftSub X σ) ⟶ C) (a : Term X)
    (b : Term (reindex B (pair (𝟙 Γ) a))) :
    Term.map (sigmaSecondMap (reindex X σ) m) ((sigmaIntro a b).reindex σ) =
      sigmaIntro (a.reindex σ)
        (Term.map (Functor.whiskerLeft (pair (A := reindex X σ) (𝟙 Δ) (a.reindex σ)).mapElements m)
          (b.reindex σ)) := rfl
 theorem sigmaEquivalencePoint {Γ Δ : Context.{u}} (X : Family Γ)
    (R Q : Family (total X)) (a : Term X) (σ : Δ ⟶ Γ)
    (f : reindex R (pair (𝟙 Γ) a) ⟶ reindex Q (pair (𝟙 Γ) a)) (E : HomotopyEquivalence f) :
    Term.map (sigmaSecondIso (reindex X σ) (equivReindexIso R Q (liftSub X σ))).hom
      ((sigmaIntro a (equivReindexSections R Q (pair (𝟙 Γ) a) ⟨f,E⟩)).reindex σ) =
    sigmaIntro (a.reindex σ)
      (equivReindexSections (reindex R (liftSub X σ)) (reindex Q (liftSub X σ))
        (pair (𝟙 Δ) (a.reindex σ)) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩) := by
  let τ := pair (𝟙 Γ) a
  let τ' := pair (A := reindex X σ) (𝟙 Δ) (a.reindex σ)
  let ρ := liftSub X σ
  have h := equivReindexIso_hom_reindex_sections R Q ρ τ'
    ((equivReindexSections R Q τ ⟨f,E⟩).reindex σ)
  have he := equivReindexSections_comp R Q τ σ f E
  have hd : (equivReindexSections R Q (τ' ≫ ρ)).symm
      ((equivReindexSections R Q τ ⟨f,E⟩).reindex σ) =
      ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ :=
    (congrArg (equivReindexSections R Q (τ' ≫ ρ)).symm he).symm.trans
      (Equiv.symm_apply_apply _ _)
  have hh := h.trans (congrArg (equivReindexSections (reindex R ρ) (reindex Q ρ) τ') hd)
  exact (mapSigmaReindex X (equiv R Q) σ _ (equivReindexIso R Q ρ).hom a
    (equivReindexSections R Q τ ⟨f,E⟩)).trans
      (congrArg (sigmaIntro (B := equiv (reindex R ρ) (reindex Q ρ)) (a.reindex σ)) hh)
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def comparison : reindex (carrierBase a) σ ≅ carrierBase (σ ≫ a) :=
  sigmaSecondIso (SmallUniverse.family Δ)
    (equivReindexIso (liftedDecode (movingSource a))
      (liftedDecode (movingTarget (Γ := Γ))) (liftSub (SmallUniverse.family Γ) σ))
theorem pointOf_reindex
    (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) :
    Term.map (comparison a σ).hom ((carrierPointOf a ⟨f,E⟩).reindex σ) =
      carrierPointOf (σ ≫ a) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ :=
  sigmaEquivalencePoint (SmallUniverse.family Γ) (liftedDecode (movingSource a))
    (liftedDecode (movingTarget (Γ := Γ))) (term a) σ f E
theorem point_reindex :
    Term.map (comparison a σ).hom ((carrierPoint a).reindex σ) = carrierPoint (σ ≫ a) := by
  have hE : (HomotopyEquivalence.ofIso (Iso.refl (liftedDecode a))).reindex σ =
      HomotopyEquivalence.ofIso (Iso.refl (liftedDecode (σ ≫ a))) :=
    HomotopyEquivalence.ofIso_reindex (Iso.refl (liftedDecode a)) σ
  exact (pointOf_reindex a σ (𝟙 _) (HomotopyEquivalence.ofIso (Iso.refl _))).trans
    (congrArg (carrierPointOf (σ ≫ a)) (Sigma.ext rfl (heq_of_eq hE)))
end SquareKit.Cubical.Presheaf.RecoveryCarrierBase

namespace SquareKit.Cubical.Presheaf.RecoveryIntervalSections
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {Q : Family (total (interval Γ))}
noncomputable def compareSections (F : Filling Q) (hF : F.Lawful)
    (s t : Term Q)
    (h : s.reindex (endpointSub Γ false) = t.reindex (endpointSub Γ false)) :
    Term (homogeneousPath Q s t) := by
  let P := homogeneousPath Q s t
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t
  let i := homogeneousReindexIso Q s t (endpointSub Γ false)
  let p : Term (homogeneousPath (reindex Q (endpointSub Γ false))
      (s.reindex (endpointSub Γ false)) (t.reindex (endpointSub Γ false))) := by
    rw [h]
    exact homogeneousRefl _
  let cap : Term (reindex P (endpointSub Γ false)) := Term.map i.inv p
  exact FP.fill (𝟙 _) (Cofibration.bot Γ) (OpenBox.empty _ cap)
noncomputable def compareFillers {Ξ : Context.{u}} {A : Family Ξ}
    (F G : Filling A) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Cofibration Γ) (b : OpenBox (reindex A p) φ) :
    Term (homogeneousPath (reindex A p) (F.fill p φ b) (G.fill p φ b)) :=
  compareSections (F.reindex p) (hF.reindex p) _ _
    ((hF.fills p φ b).1.trans (hG.fills p φ b).1.symm)
end SquareKit.Cubical.Presheaf.RecoveryIntervalSections

namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFillingChoice
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ : Context.{u}}
def convertPath {Q R : Family Γ} (h : Q = R) (s t : Term Q)
    (p : Term (homogeneousPath Q s t)) :
    Term (homogeneousPath R (s.convert h) (t.convert h)) := by
  subst R
  exact p
variable (A : Family Γ) (a : Term A) (R : Family (total A))
    (r : Term (reindex R (pair (𝟙 Γ) a)))
    (F G : Filling R) (hF : F.Lawful) (hG : G.Lawful)
noncomputable def linePath :
    Term (homogeneousPath (reindex R (IdentitySystem.evaluation A a))
      (IdentitySystem.line A a R r F) (IdentitySystem.line A a R r G)) :=
  RecoveryIntervalSections.compareFillers F G hF hG (IdentitySystem.evaluation A a)
    (Cofibration.bot _) (OpenBox.empty _ (IdentitySystem.cap A a R r))
noncomputable def mapPath :
    let P := IdentitySystem.paths A a
    Term (homogeneousPath (reindex R (projection P))
      (Term.map (Functor.whiskerLeft (projection P).mapElements (IdentitySystem.map A a R r F)) (generic P))
      (Term.map (Functor.whiskerLeft (projection P).mapElements (IdentitySystem.map A a R r G)) (generic P))) := by
  let h := congrArg (reindex R) (IdentitySystem.evaluation_one A a)
  exact convertPath h _ _
    (homogeneousReindex (linePath A a R r F G hF hG) (endpointSub _ true))
end SquareKit.Cubical.Presheaf.RecoveryIdentityFillingChoice

namespace SquareKit.Cubical.Presheaf.RecoveryExtensionChoices
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ}
noncomputable def motiveFillers
    (c : HomotopyContractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA : Filling A) (hFA : FA.Lawful) (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA F) (extendSection c a Q q FA hFA G)) := by
  let π := projection A
  let p := HomotopyLevels.pathOfContractible (c.reindex π) (FA.reindex π) (hFA.reindex π)
    (a.reindex π) (generic A)
  exact homogeneousReindex (RecoveryIdentityFillingChoice.mapPath A a Q q F G hF hG)
    (pair (A := IdentitySystem.paths A a) (𝟙 _) p)
noncomputable def baseChoices
    (c d : HomotopyContractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA GA : Filling A) (hFA : FA.Lawful) (hGA : GA.Lawful) (FQ : Filling Q) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA FQ)
      (extendSection d a Q q GA hGA FQ)) := by
  let π := projection A
  let x := a.reindex π
  let y := generic A
  let F := FA.reindex π
  let hF := hFA.reindex π
  let p := HomotopyLevels.pathOfContractible (c.reindex π) F hF x y
  let r := HomotopyLevels.pathOfContractible (d.reindex π) (GA.reindex π) (hGA.reindex π) x y
  let FP := pathFilling (F.reindex (projection (interval _))) (hF.reindex _) x y
  let hFP := pathFilling_lawful (F.reindex (projection (interval _))) (hF.reindex _) x y
  let h := HomotopyLevels.pathOfContractible
    (HomotopyLevels.pathContractible (c.reindex π) F hF x y) FP hFP p r
  exact homogeneousPathMap (IdentitySystem.map A a Q q FQ) h
noncomputable def compare
    (c d : HomotopyContractible A) (a : Term A) (Q : Family (total A))
    (q : Term (reindex Q (pair (𝟙 Γ) a)))
    (FA GA : Filling A) (hFA : FA.Lawful) (hGA : GA.Lawful)
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful) :
    Term (homogeneousPath Q (extendSection c a Q q FA hFA F)
      (extendSection d a Q q GA hGA G)) :=
  homogeneousConcat F hF (baseChoices c d a Q q FA GA hFA hGA F)
    (motiveFillers d a Q q GA hGA F G hF hG)
end SquareKit.Cubical.Presheaf.RecoveryExtensionChoices

namespace SquareKit.Cubical.Presheaf.RecoveryEquivalenceWitness
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
noncomputable def liftPath (s t : Term (equiv A B))
    (p : Term (homogeneousPath (maps A B) (sigmaFst s) (sigmaFst t)))
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :
    Term (homogeneousPath (equiv A B) s t) :=
  Term.map (PropositionExtension.pathInverse (isEquiv (universalMap A B)) s t
    (HomotopyLevels.isEquivIsProp (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))
    (mapsFilling FA hFA FB) (mapsFilling_lawful FA hFA FB hFB)
    (isEquivFilling (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))
    (isEquivFilling_lawful (universalMap A B)
      (FA.reindex (projection (maps A B))) (hFA.reindex _)
      (FB.reindex (projection (maps A B))) (hFB.reindex _))) p
noncomputable def ofMapEq
    (e f : Σ g : A ⟶ B, HomotopyEquivalence g) (h : e.1 = f.1)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :
    Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B f)) := by
  have he : sigmaFst (equivSections A B e) = encodeMap e.1 := rfl
  have hf : sigmaFst (equivSections A B f) = encodeMap f.1 := rfl
  have hm := he.trans ((congrArg encodeMap h).trans hf.symm)
  apply liftPath _ _ _ FA hFA FB hFB
  rw [hm]
  exact homogeneousRefl _
end SquareKit.Cubical.Presheaf.RecoveryEquivalenceWitness

namespace SquareKit.Cubical.Presheaf.RecoveryEquivalenceWitness
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
noncomputable def reindexRecord {Δ : Context.{u}}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Δ ⟶ Γ) :
    Σ f : reindex A σ ⟶ reindex B σ, HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft σ.mapElements e.1, e.2.reindex σ⟩
noncomputable def reindexPath {Δ : Context.{u}}
    (e : Σ f : A ⟶ B, HomotopyEquivalence f) (σ : Δ ⟶ Γ)
    (d : Σ f : reindex A σ ⟶ reindex B σ, HomotopyEquivalence f)
    (h : Functor.whiskerLeft σ.mapElements e.1 = d.1)
    (FA : Filling (reindex A σ)) (hFA : FA.Lawful)
    (FB : Filling (reindex B σ)) (hFB : FB.Lawful) :=
  ofMapEq (reindexRecord e σ) d h FA hFA FB hFB
end SquareKit.Cubical.Presheaf.RecoveryEquivalenceWitness

namespace SquareKit.Cubical.Presheaf.RecoveryNamedExtension
open CategoryTheory EquivalenceFamilies StructuredIdentity.UaComparison RecoveryEquivalenceWitness
universe u
variable {Γ Δ : Context.{u}} {D : Family Γ}
variable (c : HomotopyContractible D) (a : Term D)
    (T : Family (total D)) (R Q : Family (total T))
    (f : reindex R (liftSub T (pair (𝟙 Γ) a)) ⟶ reindex Q (liftSub T (pair (𝟙 Γ) a)))
    (E : HomotopyEquivalence f)
    (FD : Filling D) (hFD : FD.Lawful) (FT : Filling T) (hFT : FT.Lawful)
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful) (σ : Δ ⟶ Γ)
noncomputable def sourceRecord : Σ g : R ⟶ Q, HomotopyEquivalence g :=
  equivalenceFromPoint c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ
noncomputable def targetRecord :
    Σ g : reindex R (liftSub T (liftSub D σ)) ⟶ reindex Q (liftSub T (liftSub D σ)), HomotopyEquivalence g :=
  equivalenceFromPoint (c.reindex σ) (a.reindex σ) (reindex T (liftSub D σ))
    (reindex R (liftSub T (liftSub D σ))) (reindex Q (liftSub T (liftSub D σ)))
    (Functor.whiskerLeft (liftSub (reindex T (pair (𝟙 Γ) a)) σ).mapElements f)
    (E.reindex (liftSub (reindex T (pair (𝟙 Γ) a)) σ))
    (FD.reindex σ) (hFD.reindex σ) (FT.reindex (liftSub D σ)) (hFT.reindex _)
    (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
    (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)
theorem map_square :
    Functor.whiskerLeft (liftSub T (liftSub D σ)).mapElements
      (sourceRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ).1 =
      (targetRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ).1 :=
  RecoveryMapExtensionSubstitution.actual_map_reindex c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ
noncomputable def wholePath :=
  reindexPath (sourceRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ) (liftSub T (liftSub D σ))
    (targetRecord c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ)
    (map_square c a T R Q f E FD hFD FT hFT FR hFR FQ hFQ σ)
    (FR.reindex (liftSub T (liftSub D σ))) (hFR.reindex _)
    (FQ.reindex (liftSub T (liftSub D σ))) (hFQ.reindex _)
end SquareKit.Cubical.Presheaf.RecoveryNamedExtension

namespace SquareKit.Cubical.Presheaf.RecoveryIdentityBaseMap
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies StructuredIdentity
universe u
variable {Γ : Context.{u}} (A B : Family Γ) (f : A ⟶ B) (a : Term A)
def baseMap : total A ⟶ total B := PiDomain.baseMap f
def pathBase : total (IdentitySystem.paths A a) ⟶ total B :=
  projection (IdentitySystem.paths A a) ≫ baseMap A B f
def pathSection : Term (reindex (IdentitySystem.paths B (Term.map f a)) (pathBase A B f a)) :=
  Term.map (homogeneousReindexIso (reindex B (projection B))
    ((Term.map f a).reindex (projection B)) (generic B) (pathBase A B f a)).inv
    (homogeneousPathMap (Functor.whiskerLeft (IdentitySystem.base A a).mapElements f)
      (IdentitySystem.genericPath A a))
def pathTotal : total (IdentitySystem.paths A a) ⟶ total (IdentitySystem.paths B (Term.map f a)) :=
  pair (pathBase A B f a) (pathSection A B f a)
theorem genericPath :
    homogeneousReindex (IdentitySystem.genericPath B (Term.map f a)) (pathTotal A B f a) =
      homogeneousPathMap (Functor.whiskerLeft (IdentitySystem.base A a).mapElements f)
        (IdentitySystem.genericPath A a) := by
  exact Term.map_iso_roundtrip
    (homogeneousReindexIso (reindex B (projection B))
      ((Term.map f a).reindex (projection B)) (generic B) (pathBase A B f a)).symm _
theorem evaluation :
    liftSub (interval (total (IdentitySystem.paths B (Term.map f a)))) (pathTotal A B f a) ≫
      IdentitySystem.evaluation B (Term.map f a) =
    IdentitySystem.evaluation A a ≫ baseMap A B f := by
  ext I z
  apply congrArg (Sigma.mk _)
  exact congrArg (fun t => t.val ((total (interval (total (IdentitySystem.paths A a)))).elementsMk I z))
    (congrArg pathApp (genericPath A B f a))
variable (Q : Family (total B))
    (q : Term (reindex Q (pair (𝟙 Γ) (Term.map f a)))) (F : Filling Q) (hF : F.Lawful)
theorem cap_heq {Ξ : Context.{u}} (X : Family Ξ) (x : Term X)
    (R : Family (total X)) (r : Term (reindex R (pair (𝟙 Ξ) x)))
    (z : (total (IdentitySystem.paths X x)).Elements) :
    HEq ((IdentitySystem.cap X x R r).val z) (r.val ((IdentitySystem.base X x).mapElements.obj z)) :=
  Term.convert_val_heq _ _ _
include hF in
theorem line_heq :
    HEq ((IdentitySystem.line B (Term.map f a) Q q F).reindex
      (liftSub (interval (total (IdentitySystem.paths B (Term.map f a)))) (pathTotal A B f a)))
      (IdentitySystem.line A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) := by
  let κ := pathTotal A B f a
  let b := OpenBox.empty (reindex Q (IdentitySystem.evaluation B (Term.map f a)))
    (IdentitySystem.cap B (Term.map f a) Q q)
  let d := OpenBox.empty (reindex (reindex Q (baseMap A B f)) (IdentitySystem.evaluation A a))
    (IdentitySystem.cap A a (reindex Q (baseMap A B f)) q)
  have he := evaluation A B f a
  have hb : HEq (b.reindex κ) d := by
    apply OpenBox.hext (congrArg (reindex Q) he)
    · intro x hx
      exact (Bool.false_ne_true hx).elim
    · intro x
      exact (cap_heq B (Term.map f a) Q q (κ.mapElements.obj x)).trans
        (cap_heq A a (reindex Q (baseMap A B f)) q x).symm
  exact (heq_of_eq (hF.uniform (IdentitySystem.evaluation B (Term.map f a))
    (Cofibration.bot _) b κ).symm).trans (F.fill_heq he hb)
theorem map_heq {Ξ : Context.{u}} (X : Family Ξ) (x : Term X)
    (R : Family (total X)) (r : Term (reindex R (pair (𝟙 Ξ) x))) (FR : Filling R)
    (z : (total X).Elements) (p : (IdentitySystem.paths X x).obj z) :
    HEq ((IdentitySystem.map X x R r FR).app z p)
      ((IdentitySystem.line X x R r FR).val
        ((endpointSub _ true).mapElements.obj (extendObj (IdentitySystem.paths X x) z p))) :=
  Term.convert_val_heq _ _ _
include hF in
theorem map_sections :
    Term.map (Functor.whiskerLeft (projection (IdentitySystem.paths A a)).mapElements
      (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))))
      (generic (IdentitySystem.paths A a)) =
    Term.map (Functor.whiskerLeft (pathBase A B f a).mapElements
      (IdentitySystem.map B (Term.map f a) Q q F)) (pathSection A B f a) := by
  apply Term.ext
  intro x
  let z := (endpointSub (total (IdentitySystem.paths A a)) true).mapElements.obj x
  have hv := Term.val_heq_of_heq (congrArg (reindex Q) (evaluation A B f a))
    (line_heq A B f a Q q F hF) (x := z) rfl
  apply eq_of_heq
  exact (map_heq A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))
    ((projection (IdentitySystem.paths A a)).mapElements.obj x) ((generic (IdentitySystem.paths A a)).val x)).trans
      (hv.symm.trans (map_heq B (Term.map f a) Q q F ((pathBase A B f a).mapElements.obj x)
        ((pathSection A B f a).val x)).symm)
include hF in
theorem map_sections_at (p : Term (IdentitySystem.paths A a)) :
    Term.map (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) p =
      Term.map (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F))
        ((pathSection A B f a).reindex (pair (A := IdentitySystem.paths A a) (𝟙 _) p)) :=
  congrArg (fun t => t.reindex (pair (A := IdentitySystem.paths A a) (𝟙 _) p)) (map_sections A B f a Q q F hF)
noncomputable def compareMaps
    (d : HomotopyContractible B) (FB : Filling B) (hFB : FB.Lawful)
    (p : Term (IdentitySystem.paths A a))
    (r : Term (reindex (IdentitySystem.paths B (Term.map f a)) (baseMap A B f))) :
    Term (homogeneousPath (reindex Q (baseMap A B f))
      (Term.map (IdentitySystem.map A a (reindex Q (baseMap A B f)) q (F.reindex (baseMap A B f))) p)
      (Term.map (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F)) r)) := by
  let πA := projection A
  let πB := projection B
  let σ := pair (A := IdentitySystem.paths A a) (𝟙 (total A)) p
  let p' := (pathSection A B f a).reindex σ
  let i := homogeneousReindexIso (reindex B πB) ((Term.map f a).reindex πB) (generic B) (baseMap A B f)
  let cp := (HomotopyLevels.pathContractible (d.reindex πA) (FB.reindex πA) (hFB.reindex πA)
    ((Term.map f a).reindex πA) (Term.map (Functor.whiskerLeft πA.mapElements f) (generic A))).transport i.symm
  let FP := (pathFilling ((FB.reindex πB).reindex (projection (interval (total B))))
    ((hFB.reindex πB).reindex _) ((Term.map f a).reindex πB) (generic B)).reindex (baseMap A B f)
  let hFP := (pathFilling_lawful ((FB.reindex πB).reindex (projection (interval (total B))))
    ((hFB.reindex πB).reindex _) ((Term.map f a).reindex πB) (generic B)).reindex (baseMap A B f)
  rw [map_sections_at A B f a Q q F hF p]
  exact homogeneousPathMap
    (Functor.whiskerLeft (baseMap A B f).mapElements (IdentitySystem.map B (Term.map f a) Q q F))
    (HomotopyLevels.pathOfContractible cp FP hFP p' r)
noncomputable def extensionPath
    (c : HomotopyContractible A) (d : HomotopyContractible B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) :=
  compareMaps A B f a Q q F hF d FB hFB
    (HomotopyLevels.pathOfContractible (c.reindex (projection A)) (FA.reindex (projection A))
      (hFA.reindex _) (a.reindex (projection A)) (generic A))
    ((HomotopyLevels.pathOfContractible (d.reindex (projection B)) (FB.reindex (projection B))
      (hFB.reindex _) ((Term.map f a).reindex (projection B)) (generic B)).reindex (baseMap A B f))
end SquareKit.Cubical.Presheaf.RecoveryIdentityBaseMap

namespace SquareKit.Cubical.Presheaf.RecoverySigmaData
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} (X : Family Γ) (R Q : Family (total X)) (σ : Δ ⟶ Γ)
abbrev oldBase := sigma X (equiv R Q)
abbrev newBase := sigma (reindex X σ) (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)))
def unpack : total (oldBase X R Q) ⟶ total (equiv R Q) := FiberwiseHomotopyRetracts.totalPoint
def oldSub : total (reindex (oldBase X R Q) σ) ⟶ total (oldBase X R Q) := liftSub (oldBase X R Q) σ
noncomputable def newSub : total (reindex (oldBase X R Q) σ) ⟶ total (newBase X R Q σ) :=
 PiDomain.baseMap (sigmaSecondIso (reindex X σ) (equivReindexIso R Q (liftSub X σ))).hom
abbrev oldProjection := oldSub X R Q σ ≫ unpack X R Q ≫ projection (equiv R Q)
noncomputable abbrev newProjection := newSub X R Q σ ≫ unpack (reindex X σ) (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)) ≫ projection (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)))
noncomputable def oldDecoded :=
 (equivReindexSections R Q (oldProjection X R Q σ)).symm
  (((generic (equiv R Q)).reindex (unpack X R Q)).reindex (oldSub X R Q σ))
noncomputable def mappedRaw : Term (reindex
    (equiv (reindex R (liftSub X σ)) (reindex Q (liftSub X σ))) (newProjection X R Q σ)) :=
 Term.map (Functor.whiskerLeft (newProjection X R Q σ).mapElements (equivReindexIso R Q (liftSub X σ)).hom)
  (((generic (equiv R Q)).reindex (unpack X R Q)).reindex (oldSub X R Q σ))
noncomputable def mappedDecoded :
    Σ f : reindex R (oldProjection X R Q σ) ⟶ reindex Q (oldProjection X R Q σ), HomotopyEquivalence f :=
 (equivReindexSections (reindex R (liftSub X σ)) (reindex Q (liftSub X σ)) (newProjection X R Q σ)).symm (mappedRaw X R Q σ)
theorem decoded : mappedDecoded X R Q σ = oldDecoded X R Q σ := by
 let ρ := liftSub X σ
 let τ := newProjection X R Q σ
 let s := ((generic (equiv R Q)).reindex (unpack X R Q)).reindex (oldSub X R Q σ)
 have h := congrArg (equivReindexSections (reindex R ρ) (reindex Q ρ) τ).symm
   (equivReindexIso_hom_reindex_sections R Q ρ τ s)
 exact h.trans ((equivReindexSections (reindex R ρ) (reindex Q ρ) τ).symm_apply_apply
   ((equivReindexSections R Q (τ ≫ ρ)).symm s))
end SquareKit.Cubical.Presheaf.RecoverySigmaData

namespace SquareKit.Cubical.Presheaf.RecoverySIPData
set_option backward.isDefEq.respectTransparency false
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence StructureIdentity.Native.SIP
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
def oldSub : total (reindex (carrierBase a) σ) ⟶ total (carrierBase a) := liftSub (carrierBase a) σ
noncomputable def newSub : total (reindex (carrierBase a) σ) ⟶ total (carrierBase (σ ≫ a)) :=
  PiDomain.baseMap (RecoveryCarrierBase.comparison a σ).hom
theorem source_eq : reindex (sourceCarrier a) (oldSub a σ) =
    reindex (sourceCarrier (σ ≫ a)) (newSub a σ) := rfl
theorem target_eq : reindex (targetCarrier a) (oldSub a σ) =
    reindex (targetCarrier (σ ≫ a)) (newSub a σ) := rfl
theorem targetData_eq : reindex (targetData .carrier a) (oldSub a σ) =
    reindex (targetData .carrier (σ ≫ a)) (newSub a σ) := rfl
noncomputable def sourceRecord :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft (oldSub a σ).mapElements (carrierEquivalence a).1,
    (carrierEquivalence a).2.reindex (oldSub a σ)⟩
noncomputable def targetRecord :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  ⟨Functor.whiskerLeft (newSub a σ).mapElements (carrierEquivalence (σ ≫ a)).1,
    (carrierEquivalence (σ ≫ a)).2.reindex (newSub a σ)⟩
noncomputable def oldDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
    (oldSub a σ ≫ carrierProjection a)).symm
    (((generic (basedEquivalences a)).reindex (unpackCarriers a)).reindex (oldSub a σ))
noncomputable def newDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm
    (((generic (basedEquivalences (σ ≫ a))).reindex (unpackCarriers (σ ≫ a))).reindex (newSub a σ))
theorem oldDecoded_eq : oldDecoded a σ = sourceRecord a σ :=
  StructureIdentity.Native.equivReindexSections_symm_reindex
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
    (carrierProjection a) (oldSub a σ) ((generic (basedEquivalences a)).reindex (unpackCarriers a))
theorem newDecoded_eq : newDecoded a σ = targetRecord a σ :=
  StructureIdentity.Native.equivReindexSections_symm_reindex
    (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (carrierProjection (σ ≫ a)) (newSub a σ)
    ((generic (basedEquivalences (σ ≫ a))).reindex (unpackCarriers (σ ≫ a)))
noncomputable def mappedRaw : Term (reindex (basedEquivalences (σ ≫ a))
    (newSub a σ ≫ carrierProjection (σ ≫ a))) :=
  Term.map (Functor.whiskerLeft (newSub a σ ≫ carrierProjection (σ ≫ a)).mapElements
    (equivReindexIso (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ)))
      (liftSub (SmallUniverse.family Γ) σ)).hom)
    (((generic (basedEquivalences a)).reindex (unpackCarriers a)).reindex (oldSub a σ))
noncomputable def mappedDecoded :
    Σ f : reindex (sourceCarrier a) (oldSub a σ) ⟶ reindex (targetCarrier a) (oldSub a σ), HomotopyEquivalence f :=
  (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (mappedRaw a σ)
theorem mappedRaw_eq : mappedRaw a σ =
    ((generic (basedEquivalences (σ ≫ a))).reindex (unpackCarriers (σ ≫ a))).reindex (newSub a σ) := by
  apply Term.ext
  intro x
  rfl
theorem mappedDecoded_eq_new : mappedDecoded a σ = newDecoded a σ :=
  congrArg (equivReindexSections (liftedDecode (movingSource (σ ≫ a))) (liftedDecode (movingTarget (Γ := Δ)))
    (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (mappedRaw_eq a σ)
noncomputable def genericOld := RecoverySigmaData.oldDecoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
noncomputable def genericNew := RecoverySigmaData.mappedDecoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem genericOld_eq : genericOld a σ = oldDecoded a σ := rfl
noncomputable def genericRaw := RecoverySigmaData.mappedRaw (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem genericRaw_eq : genericRaw a σ = mappedRaw a σ := by
  apply Term.ext
  intro x
  rfl
theorem decodeFunctions :
    (equivReindexSections (reindex (liftedDecode (movingSource a)) (liftSub (SmallUniverse.family Γ) σ))
      (reindex (liftedDecode (movingTarget (Γ := Γ))) (liftSub (SmallUniverse.family Γ) σ))
      (RecoverySigmaData.newProjection (SmallUniverse.family Γ)
        (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ)).symm =
    (equivReindexSections (liftedDecode (movingSource (σ ≫ a)))
      (liftedDecode (movingTarget (Γ := Δ)))
      (newSub a σ ≫ carrierProjection (σ ≫ a))).symm := by
  congr 2
theorem genericNew_eq : genericNew a σ = mappedDecoded a σ :=
  (Equiv.congr_fun (decodeFunctions a σ) (genericRaw a σ)).trans
    (congrArg (equivReindexSections (liftedDecode (movingSource (σ ≫ a)))
      (liftedDecode (movingTarget (Γ := Δ)))
      (newSub a σ ≫ carrierProjection (σ ≫ a))).symm (genericRaw_eq a σ))
theorem generic_eq : genericNew a σ = genericOld a σ :=
  RecoverySigmaData.decoded (SmallUniverse.family Γ)
    (liftedDecode (movingSource a)) (liftedDecode (movingTarget (Γ := Γ))) σ
theorem mappedDecoded_eq_old : mappedDecoded a σ = oldDecoded a σ :=
  (genericNew_eq a σ).symm.trans ((generic_eq a σ).trans (genericOld_eq a σ))
theorem decoded_bridge : oldDecoded a σ = newDecoded a σ :=
  (mappedDecoded_eq_old a σ).symm.trans (mappedDecoded_eq_new a σ)
theorem records : sourceRecord a σ = targetRecord a σ :=
  (oldDecoded_eq a σ).symm.trans ((decoded_bridge a σ).trans (newDecoded_eq a σ))
end SquareKit.Cubical.Presheaf.RecoverySIPData

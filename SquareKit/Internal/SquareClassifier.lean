import SquareKit.Internal.SierpinskiVaryingBase

/-! Two independent propositions. Classify the inner one over the fixed
base, then use the varying-base cone for the outer one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.TwoPropositions
open CategoryTheory Limits Functor GeometricMorphism Sierpinski
universe u v uB vB
variable {B : Type uB} [Category.{vB} B]

instance strictInitial [HasInitial B] [HasStrictInitialObjects B] : HasStrictInitialObjects (Arrow B) where
  out {I A} f h := by
    have := (IsInitial.isInitialObj Arrow.leftFunc I h).isIso_to f.left
    have := (IsInitial.isInitialObj Arrow.rightFunc I h).isIso_to f.right
    exact Arrow.isIso_of_isIso_left_of_isIso_right f

variable [HasInitial B] [HasFiniteLimits B] [HasStrictInitialObjects B]
variable {F : Type*} [Category F] [HasFiniteLimits F]

abbrev square (B : Type uB) [Category.{vB} B] [HasInitial B] [HasFiniteLimits B] :=
  (ArrowGeometry.projection (Arrow B)).comp (ArrowGeometry.projection B)

abbrev outer (k : GeometricMorphism F (Arrow (Arrow B))) := interpret k
abbrev inner (k : GeometricMorphism F (Arrow (Arrow B))) :=
  interpret (k.comp (ArrowGeometry.projection (Arrow B)))

variable {h : GeometricMorphism F B}

def lower (k : Lift h (square B)) : Lift h (ArrowGeometry.projection B) :=
  ⟨k.morphism.comp (ArrowGeometry.projection (Arrow B)), k.comparison⟩

def lowerMap {k l : Lift h (square B)} (a : k ⟶ l) : lower k ⟶ lower l :=
  ⟨whiskerLeft (ArrowGeometry.diagonal (Arrow B)) a.transformation, a.over⟩

instance thin {k l : Lift h (square B)} : Subsingleton (k ⟶ l) where
  allEq a b := by
    apply Lift.Hom.ext
    let K := (canonicalCone (ArrowGeometry.projection (Arrow B))).obj k.morphism
    let L := (canonicalCone (ArrowGeometry.projection (Arrow B))).obj l.morphism
    apply natTrans_ext (k := K.lift) (l' := L.lift)
    · intro X
      exact congrArg (fun f => f.transformation.app X) (Subsingleton.elim (lowerMap a) (lowerMap b))
    · exact congrArg (fun f => f.hom.left)
        (Subsingleton.elim (interpretation.map a.transformation) (interpretation.map b.transformation))

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {g : GeometricMorphism (Sheaf J (Type (max u v))) B}

/-- A pair of inclusions determines the transformation, including its base square. -/
def transform {k l : Lift g (square B)}
    (p : outer k.morphism ⟶ outer l.morphism) (q : inner k.morphism ⟶ inner l.morphism) :
    k ⟶ l := by
  let a : lower k ⟶ lower l := (classifier J g).functor.preimage q
  let K := (canonicalCone (ArrowGeometry.projection (Arrow B))).obj k.morphism
  let L := (canonicalCone (ArrowGeometry.projection (Arrow B))).obj l.morphism
  let t := coneMap J (𝟭 _) (k := K) (l := L) a.transformation p
  refine ⟨t.top, ?_⟩
  have e : whiskerLeft (ArrowGeometry.diagonal (Arrow B)) t.top = a.transformation := by
    have r := t.over
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at r
    rw [Category.comp_id, Category.id_comp] at r
    exact r
  apply NatTrans.ext
  funext X
  have r := congrArg (fun f => f.app ((ArrowGeometry.diagonal B).obj X)) e
  exact (congrArg (fun f => f ≫ l.comparison.hom.app X) r).trans
    (congrArg (fun f => f.app X) a.over)

variable (g) (P Q : MonoOver (⊤_ (Sheaf J (Type (max u v)))))

def realize : Lift g (square B) := by
  let q := classified J g Q
  let p := classified J q.morphism P
  exact ⟨p.morphism, isoWhiskerLeft (ArrowGeometry.diagonal B) p.comparison ≪≫ q.comparison⟩

def outerIso : outer (realize J g P Q).morphism ≅ P :=
  classifiedGenericIso J (classified J g Q).morphism P

def innerIso : inner (realize J g P Q).morphism ≅ Q := by
  let p := classified J (classified J g Q).morphism P
  exact MonoOver.isoMk (g := interpret (classified J g Q).morphism) (p.comparison.app (generic B)) (terminal.hom_ext _ _) ≪≫
    classifiedGenericIso J g Q

end SquareKit.Internal.TwoPropositions

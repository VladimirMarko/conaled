import SquareKit.Internal.ChainGeometry
import SquareKit.Internal.SquareClassifier

/-! Classify nested propositions by composable arrows. A pair of independent
propositions restricts to the conjunction of the pair and the second
proposition. An entailment identifies the former with the first. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.Entailment
open CategoryTheory Limits Functor GeometricMorphism TwoPropositions
universe u v uB vB
variable {B : Type uB} [Category.{vB} B] [HasInitial B] [HasFiniteLimits B]
  [HasStrictInitialObjects B] {F : Type*} [Category F] [HasFiniteLimits F]

/-- The two generic carriers along the top and right edges are 001 and 011. -/
def implies (B : Type uB) [Category.{vB} B] [HasInitial B] [HasFiniteLimits B] :
    (path B).obj (Sierpinski.generic (Arrow B)) ⟶
      (path B).obj ((ArrowGeometry.diagonal (Arrow B)).obj (Sierpinski.generic B)) where
  left := initial.to _
  right := terminal.from _
  w := terminal.hom_ext _ _

def evaluate (k : GeometricMorphism F (Chain B)) : Model F :=
  Arrow.mk (show outer (k.comp (inclusion B)) ⟶ inner (k.comp (inclusion B)) from
    MonoOver.homMk (k.inverseImage.map (implies B)) (terminal.hom_ext _ _))

def generic : Model (Chain B) := evaluate (.identity _)

variable {h : GeometricMorphism F B}
def extend (k : Lift h (projection B)) : Lift h (square B) :=
  ⟨k.morphism.comp (inclusion B), k.comparison⟩

def extendMap {k l : Lift h (projection B)} (a : k ⟶ l) : extend k ⟶ extend l :=
  ⟨whiskerLeft (path B) a.transformation, a.over⟩

instance thin {k l : Lift h (projection B)} : Subsingleton (k ⟶ l) where
  allEq a b := by
    apply Lift.Hom.ext
    apply NatTrans.ext
    funext X
    exact congrArg (fun f => f.transformation.app ((early B).obj X))
      (Subsingleton.elim (extendMap a) (extendMap b))

def interpretation (h : GeometricMorphism F B) : Lift h (projection B) ⥤ Model F where
  obj k := evaluate k.morphism
  map a := Arrow.homMk (Sierpinski.interpretation.map (extendMap a).transformation)
    (Sierpinski.interpretation.map (lowerMap (extendMap a)).transformation)
    (Subsingleton.elim _ _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def restrictMap {k l : Lift h (projection B)} (a : extend k ⟶ extend l) : k ⟶ l where
  transformation := whiskerLeft (early B) a.transformation
  over := by
    apply NatTrans.ext
    funext X
    let Y := (square B).inverseImage.obj X
    have t := a.transformation.naturality ((earlyAdj B).counit.app Y)
    change k.morphism.inverseImage.map (𝟙 _) ≫ a.transformation.app Y =
      a.transformation.app ((early B).obj ((path B).obj Y)) ≫
        l.morphism.inverseImage.map (𝟙 _) at t
    rw [k.morphism.inverseImage.map_id, l.morphism.inverseImage.map_id, Category.id_comp] at t
    have t := t.trans (Category.comp_id (a.transformation.app ((early B).obj ((path B).obj Y))))
    exact (congrArg (fun f => f ≫ l.comparison.hom.app X) t.symm).trans
      (congrArg (fun f => f.app X) a.over)

/-- The counit fixes squares whose left edge is an identity. -/
def constantIso :
    ArrowGeometry.diagonal (Arrow B) ⋙ path B ⋙ early B ≅ ArrowGeometry.diagonal (Arrow B) := by
  let t := whiskerLeft (ArrowGeometry.diagonal (Arrow B)) (earlyAdj B).counit
  have hi (X : Arrow B) : IsIso (t.app X) := by
    have : IsIso (t.app X).left := inferInstanceAs (IsIso (𝟙 X))
    have : IsIso (t.app X).right.left := inferInstanceAs (IsIso (𝟙 X.left))
    have : IsIso (t.app X).right.right := inferInstanceAs (IsIso (𝟙 X.right))
    have : IsIso (t.app X).right := Arrow.isIso_of_isIso_left_of_isIso_right _
    exact Arrow.isIso_of_isIso_left_of_isIso_right _
  have := NatIso.isIso_of_isIso_app t
  exact asIso t

def restrict (k : Lift h (square B)) : Lift h (projection B) where
  morphism := k.morphism.comp (collapse B)
  comparison := isoWhiskerRight (isoWhiskerLeft (ArrowGeometry.diagonal B) constantIso)
    k.morphism.inverseImage ≪≫ k.comparison

/-- The boundary product maps into the square with the lower-left vertex
replaced by its upper-left vertex. -/
def meetMap :
    (ArrowGeometry.initialArrow (Arrow B)).obj (Sierpinski.generic B) ⟶
      (early B).obj ((path B).obj (Sierpinski.generic (Arrow B))) := by
  let d := IsTerminal.isTerminalObj Arrow.rightFunc (⊤_ (Arrow B)) terminalIsTerminal
  refine Arrow.homMk (initial.to _) (Arrow.homMk (initial.to _) (d.from _) ?_) ?_
  · exact initial.hom_ext _ _
  · exact initial.hom_ext _ _

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (g : GeometricMorphism (Sheaf J (Type (max u v))) B)

instance full : (interpretation g).Full where
  map_surjective {k l} f :=
    ⟨restrictMap (transform J (k := extend k) (l := extend l) f.left f.right), Subsingleton.elim _ _⟩

instance faithful : (interpretation g).Faithful where
  map_injective _ := Subsingleton.elim _ _

variable (M : Model (Sheaf J (Type (max u v))))

def classified := restrict (realize J g M.left M.right)

def conclusionIso : ((interpretation g).obj (classified J g M)).right ≅ M.right :=
  MonoOver.isoMk (g := inner (realize J g M.left M.right).morphism)
    ((realize J g M.left M.right).morphism.inverseImage.mapIso
      (constantIso.app (Sierpinski.generic B))) (terminal.hom_ext _ _) ≪≫
    innerIso J g M.left M.right

def premiseForward : ((interpretation g).obj (classified J g M)).left ⟶ M.left :=
  MonoOver.homMk ((realize J g M.left M.right).morphism.inverseImage.map
    ((earlyAdj B).counit.app (Sierpinski.generic (Arrow B))) ≫
      (outerIso J g M.left M.right).hom.hom.left) (terminal.hom_ext _ _)

/-- The axiom supplies the second projection into the intersection. -/
def premiseBackward : M.left ⟶ ((interpretation g).obj (classified J g M)).left := by
  let H := (realize J g M.left M.right).morphism.inverseImage
  let l := BinaryFan.isLimitMapConeEquiv (isLimitOfPreserves H
    (ArrowPresentation.boundaryIsProduct (Sierpinski.generic B)))
  let t := BinaryFan.IsLimit.lift' l (outerIso J g M.left M.right).inv.hom.left
    (M.hom.hom.left ≫ (innerIso J g M.left M.right).inv.hom.left)
  exact MonoOver.homMk (t.val ≫ H.map meetMap) (terminal.hom_ext _ _)

def modelIso : (interpretation g).obj (classified J g M) ≅ M :=
  Arrow.isoMk ⟨premiseForward J g M, premiseBackward J g M,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩ (conclusionIso J g M) (Subsingleton.elim _ _)

instance essentiallySurjective : (interpretation g).EssSurj where
  mem_essImage M := ⟨classified J g M, ⟨modelIso J g M⟩⟩

instance equivalence : (interpretation g).IsEquivalence where

def classifier : Lift g (projection B) ≌ Model (Sheaf J (Type (max u v))) :=
  (interpretation g).asEquivalence

end SquareKit.Internal.Entailment

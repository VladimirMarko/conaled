import SquareKit.Internal.RegularTransport
import SquareKit.Internal.ContinuousAdjunction
import SquareKit.Internal.SierpinskiGeneric
import Examples.SheafFormula

/-! The overlap point of the diamond sees witnesses which do not glue.
The domain point of the arrow topos gives the negation boundary. -/
namespace Examples.RegularTransport
open CategoryTheory Limits Opposite SquareKit.Internal
open Examples.SheafImage Examples.SheafImage.Diamond Examples.SheafBaseChange
open Examples.SheafFormula
noncomputable section

def toX : (a : Diamond) → (a ⟶ X)
  | W => .wx
  | U => .ux
  | V => .vx
  | X => .id X

abbrev atObject (a : Diamond) := (Functor.const Diamond).obj a

local instance {a b : Diamond} : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (Examples.SheafImage.Arrow a b))

def overlapAdjunction : atObject W ⊣ atObject X :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun a b => {
      toFun := fun _ => toX a
      invFun := fun _ => fromW b
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
    homEquiv_naturality_right := by intros; apply Subsingleton.elim }

local instance (a : Diamond) : (atObject a).IsContinuous topology topology where
  op_comp_isSheaf_of_types G := by
    intro b S hS x hx
    have hw := hS W (fromW b) (by decide)
    refine ⟨@x W (fromW b) hw, ?_, ?_⟩
    · intro c f hf
      have t := hx (𝟙 W) (fromW c) hw hf
        ((inferInstance : Subsingleton (Examples.SheafImage.Arrow W b)).elim _ _)
      simpa [atObject] using t
    · intro t ht
      simpa [atObject] using ht (fromW b) hw

def overlap : GeometricMorphism (Sheaf topology Type) (Sheaf topology Type) :=
  .ofContinuousAdjunction topology topology overlapAdjunction

abbrev changed := Regular.model relModel sort_sheaves overlap.inverseImage relation_sheaves

/-- The original closed existential is true locally but false for sectionwise
evaluation. In the transported model even sectionwise evaluation succeeds. -/
theorem witnesses :
    (interp existsE).obj (op X) (Examples.SheafContexts.empty (op X)) ∧
    (¬ existsE.Eval (relModel.fiber (op X)) (Examples.SheafContexts.empty (op X))) ∧
    existsE.Eval (changed.fiber (op X)) (Examples.SheafContexts.empty (op W)) :=
  ⟨existsE_at_X, evaluated_existsE_false, false, rfl⟩

theorem existential_image :
    (SheafContexts.formula changed (Regular.carriers relModel sort_sheaves overlap.inverseImage)
      existsE).obj (op X) (Examples.SheafContexts.empty (op W)) := by
  have h := Regular.formula_compare relModel sort_sheaves relation_sheaves overlap existsE
  have hw := (interp existsE).map (show W ⟶ X from toX W).op existsE_at_X
  have t : (SquareKit.SheafPredicate.transport overlap.inverseImage
      (X := SheafContexts.context relModel sort_sheaves []) _ (interp_isSheaf existsE)).obj
      (op X) (Examples.SheafContexts.empty (op W)) := ⟨⟨_, hw⟩, by funext s i; cases i⟩
  rw [h] at t
  exact t

/-- Every closed premise entails local existence, even before transport. -/
theorem valid_after (p : Formula Examples.SheafContexts.Op [] Relation) :
    SheafContexts.Valid changed (Regular.carriers relModel sort_sheaves overlap.inverseImage)
      p existsE := by
  apply Regular.valid relModel sort_sheaves relation_sheaves overlap
  change interp p ≤ interp existsE
  rw [existsE_image, Examples.SheafContexts.context_top]
  exact le_top

/-- For a proposition P, negation classifies those T with no nonempty
generalized element in common with P. The empty arrow has both ends empty. -/
def negates (P N : CategoryTheory.Arrow Type) : Prop :=
  ∀ T : CategoryTheory.Arrow Type, Nonempty (T ⟶ N) ↔
    ∀ A : CategoryTheory.Arrow Type, (A ⟶ T) → (A ⟶ P) → IsEmpty A.right

def zero : CategoryTheory.Arrow Type := CategoryTheory.Arrow.mk (𝟙 (PEmpty : Type))

theorem generic_negation : negates (Sierpinski.generic Type) zero := by
  intro T
  constructor
  · rintro ⟨f⟩ A g _
    exact ⟨fun x => (f.right (g.right x)).elim⟩
  · intro h
    have empty : IsEmpty T.right := by
      refine ⟨fun x => ?_⟩
      let A := Sierpinski.generic Type
      let g : A ⟶ T := CategoryTheory.Arrow.homMk (initial.to _) (↾fun _ => x)
        (by apply initial.hom_ext)
      exact (h A g (𝟙 _)).false (Types.terminalIso.inv PUnit.unit)
    exact ⟨CategoryTheory.Arrow.homMk (↾fun x => isEmptyElim (T.hom x))
      (↾fun x => isEmptyElim x) (by ext x; exact isEmptyElim (T.hom x))⟩

/-- The same universal property in sets. -/
def negatesSet (P N : Type) : Prop :=
  ∀ T : Type, Nonempty (T ⟶ N) ↔ ∀ A : Type, (A ⟶ T) → (A ⟶ P) → IsEmpty A

theorem domain_fails :
    ¬ negatesSet ((ArrowGeometry.falsePoint Type).inverseImage.obj (Sierpinski.generic Type))
      ((ArrowGeometry.falsePoint Type).inverseImage.obj zero) := by
  intro h
  obtain ⟨f⟩ := (h Unit).mpr fun A _ g => ⟨fun x => (Types.initialIso.hom (g x)).elim⟩
  exact (show PEmpty from f ()).elim

end
end Examples.RegularTransport

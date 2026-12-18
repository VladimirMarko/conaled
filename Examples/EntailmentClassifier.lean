import SquareKit.Internal.EntailmentChange
import Examples.SierpinskiSheaf
import SquareKit.SheafPredicate

/-! The three points of the chain and a genuinely local model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Examples.EntailmentClassifier
open CategoryTheory Limits Opposite SquareKit.Internal Entailment ArrowGeometry

abbrev Points := GeometricMorphism.Lift (GeometricMorphism.identity Type) (Entailment.projection Type)

def first : Points :=
  ⟨((falsePoint Type).comp (falsePoint (Arrow Type))).comp (collapse Type), Iso.refl _⟩

def middle : Points :=
  ⟨((truePoint Type).comp (falsePoint (Arrow Type))).comp (collapse Type), Iso.refl _⟩

def last : Points :=
  ⟨((truePoint Type).comp (truePoint (Arrow Type))).comp (collapse Type), Iso.refl _⟩

abbrev seen (k : Points) := (interpretation (GeometricMorphism.identity Type)).obj k

theorem first_values :
    IsEmpty (seen first).left.obj.left ∧ IsEmpty (seen first).right.obj.left :=
  ⟨⟨fun x => PEmpty.elim (Types.initialIso.hom (((premiseComparison _).app first).inv.hom.left x))⟩,
    ⟨fun x => PEmpty.elim (Types.initialIso.hom x)⟩⟩

theorem middle_values :
    IsEmpty (seen middle).left.obj.left ∧ Nonempty (seen middle).right.obj.left :=
  ⟨⟨fun x => PEmpty.elim (Types.initialIso.hom (((premiseComparison _).app middle).inv.hom.left x))⟩,
    ⟨(Types.terminalIso.inv PUnit.unit)⟩⟩

theorem last_values :
    Nonempty (seen last).left.obj.left ∧ Nonempty (seen last).right.obj.left :=
  ⟨⟨((premiseComparison _).app last).hom.hom.left (Types.terminalIso.inv PUnit.unit)⟩, ⟨(Types.terminalIso.inv PUnit.unit)⟩⟩

theorem excluded (M : Model Type) (p : Nonempty M.left.obj.left) :
    Nonempty M.right.obj.left := p.map M.hom.hom.left

def advance : first ⟶ middle :=
  ⟨CategoryTheory.Functor.whiskerLeft ((collapse Type).inverseImage ⋙ (falsePoint (Arrow Type)).inverseImage)
    (falseToTrue Type), by ext; rfl⟩

theorem irreversible : ¬ IsIso advance := by
  intro h
  let a := (interpretation (GeometricMorphism.identity Type)).map (inv advance)
  exact first_values.2.false (a.right.hom.left middle_values.2.some)

open Examples.SheafImage Examples.SheafImage.Diamond SquareKit.SheafPredicate
open Examples.SierpinskiSheaf (S)

/-- U and its overlap W support a proposition. Any proposed complement
must hold at V and hence W, where disjointness rules it out. -/
theorem no_complement (Q : Subfunctor Examples.SheafImage.terminal.obj)
    (h : join selective Q = ⊤) (d : selective ⊓ Q ≤ bottom Examples.SheafImage.terminal) :
    False := by
  have b : (join selective Q).obj (op V) () := by rw [h]; trivial
  have v := b V (𝟙 V) (by decide)
  have q : Q.obj (op V) () := by
    rcases v with (hs | hq)
    · change V = W ∨ V = U at hs
      cases hs <;> contradiction
    · exact hq
  have w := Q.map (show W ⟶ V from Examples.SheafImage.Arrow.wv).op q
  have z := d (op W) (a := ()) ⟨Or.inl rfl, w⟩
  exact (mem_bottom _).mp z W (𝟙 W) (by decide)

def localProposition : MonoOver (⊤_ S) :=
  MonoOver.mk (inclusion selective selective_isSheaf ≫
    (Examples.SheafImage.terminalIsTerminal.uniqueUpToIso Limits.terminalIsTerminal).hom)

abbrev localModel := (withTruth S).obj localProposition
abbrev classify := classifier topology (GeometricMorphism.identity S)

def recover : classify.functor.obj (classify.inverse.obj localModel) ≅ localModel :=
  classify.counitIso.app localModel

/-- Pulling the generic pair back to the middle point gives false and true. -/
example : IsEmpty ((pull middle.morphism).obj generic).left.obj.left ∧
    Nonempty ((pull middle.morphism).obj generic).right.obj.left := by
  let e := genericComparison _ middle
  exact ⟨⟨fun x => middle_values.1.false (e.inv.left.hom.left x)⟩,
    ⟨e.hom.right.hom.left middle_values.2.some⟩⟩

abbrev base := GeometricMorphism.identity S

example :
    (forgetConclusion base).obj (classified topology base localModel) ≅
      Sierpinski.classified topology base localProposition :=
  recoverWithTruth topology base localProposition

example :
    (forgetPremise base).obj
      (classified topology base ((Entailment.diagonal S).obj localProposition)) ≅
      Sierpinski.classified topology base localProposition :=
  recoverDiagonal topology base localProposition

end Examples.EntailmentClassifier

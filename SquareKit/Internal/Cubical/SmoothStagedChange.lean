import SquareKit.Internal.Cubical.SmoothStagedBinding
import SquareKit.Internal.Cubical.SmoothTwoStepsChange

/-! Recover both Family applications over the datum parameter.
The resulting family is the one used by the binding's transport. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter
universe u

namespace SectionSpace.TwoSteps.Change
variable {A B C W X Y Z X' Y' Z' : Ordinary.{u}} {i : A ⟶ B} {j : B ⟶ C} {p : C ⟶ W}
    {s : X ⟶ W} {v : Y ⟶ X} {f : Y ⟶ C} {t : Z ⟶ Y} {n : Z ⟶ A}
    (k : IsPullback v f s p) (e : IsPullback t n f (i ≫ j))
    {a : X' ⟶ X} {b : Y' ⟶ Y} {c : Z' ⟶ Z} {v' : Y' ⟶ X'} {t' : Z' ⟶ Y'}
    (h : IsPullback v' b a v) (g : IsPullback t' c b t)

def along : Change k e (h.paste_vert k) (g.paste_vert e) :=
  ⟨a, b, c, rfl, h.w.symm, rfl, g.w.symm, rfl⟩

end SectionSpace.TwoSteps.Change

namespace Crisp.Diagonal.Binding
variable {A X K : Context.{u}} {r : X ⟶ A} {x : A ⟶ X} {π : A ⟶ K} {hx : x ≫ r = 𝟙 _}
    {U M T B : Ordinary.{u}} {p : T ⟶ δ A} {d : M ⟶ U}
    {j : δ X ⟶ B} {l : B ⟶ T} {Q : LocalOperations d}
    {D : Presentation (delta r) (delta x) (j ≫ l) p}
    {I : Universal j (l ≫ p) (toUnit U)} {O : Universal l p (toUnit U)}
    (J : Binding D π hx Q)

abbrev parameter_square := (IsPullback.of_hasPullback p (delta (forget π r U))).flip
abbrev datum_square := (IsPullback.of_hasPullback (pullback.snd p (delta (forget π r U)))
  (delta (toFirst π r x hx U d))).flip

abbrev datumMap := TwoSteps.Change.along (parameter_square (p := p) (π := π) (r := r) (U := U))
  J.before.square datum_square J.afterDatum.square

abbrev After (I : Universal j (l ≫ p) (toUnit U)) (O : Universal l p (toUnit U)) :=
  TwoSteps (datum_square.paste_vert (parameter_square (p := p) (π := π) (r := r) (U := U)))
    (J.afterDatum.square.paste_vert J.before.square) I O (family π r x hx U d)
    (J.datumMap.total ≫ J.familyName)

variable (R : Diagonal.Along hx D I O J.before J.familyName)

theorem after_datum :
    ∃ S : J.After I O, S.first.result.value = J.datumMap.mid ≫ R.first.result.value :=
  J.datumMap.restrict R

theorem intermediate (S : J.After I O) :
    S.first.result.value = J.datumMap.mid ≫ R.first.result.value ∧
    enter (J.afterDatum.square.paste_vert J.before.square) ≫ S.first.result.value =
      family π r x hx U d ∧
    J.afterDatum.leaf ≫ J.datumMap.total ≫ J.familyName = family π r x hx U d :=
  ⟨(J.datumMap.compare R S rfl).1, S.inner, S.both⟩

end Crisp.Diagonal.Binding
end SquareKit.Cubical.SmoothModes

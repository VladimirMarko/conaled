import SquareKit.Internal.Cubical.SmoothRuleInstance

/-! Recover the motive parameter by evaluating at the whole path
context. This comparison allows two different target displays. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A X K B Y L : Context.{u}} {x : A ⟶ X}
    {U M D T : Ordinary.{u}} {P : δ X ⟶ D} {d : M ⟶ U} {z : δ A ⟶ T}
    {f : T ⟶ M} {g : D ⟶ U} {q : T ⟶ D} {π : B ⟶ K} {r : Y ⟶ B}
    {y : B ⟶ Y} {a : A ⟶ L} {b : X ⟶ A} {l : L ⟶ K} {m : A ⟶ B} {n : X ⟶ Y}
    {hy : y ≫ r = 𝟙 _} {R : Rule π r y hy d}
    (S : Instance R a b x l m n f g P q z)

abbrev motiveMap := S.parameter ≫ branches π r y hy U d
abbrev underMotive := S.firstMap ≫ toFirst π r y hy U d
abbrev overPath := S.pathMap ≫ finalPath π r y hy U d

theorem motive_base : S.motiveMap ≫ motives π r U = l :=
  (Category.assoc _ _ _).trans S.base

theorem motive_first : IsPullback S.underMotive a (first π r U) S.motiveMap :=
  S.firstSquare.paste_horiz (IsPullback.of_hasPullback _ _)

theorem motive_path : IsPullback S.overPath b (rest π r U) S.underMotive :=
  S.pathSquare.paste_horiz (IsPullback.of_hasPullback _ _)

theorem under_forget : S.underMotive ≫ forget π r U = m :=
  (Category.assoc _ _ _).trans S.first_eq

theorem path_forget : S.overPath ≫ path π r U = n :=
  (Category.assoc _ _ _).trans S.path_eq

variable (h : IsPullback m a π l) (k : IsPullback n b r m)

theorem read_motive :
    applyAt (k.paste_vert h) (i := toUnit _) (q := toUnit U) S.motiveMap S.motive_base =
      P ≫ g := by
  refine (read_argument (k.paste_vert h) (square π r U) S.motive_base S.overPath
    (S.motive_path.paste_vert S.motive_first).w S.path_forget).symm.trans ?_
  exact (Category.assoc (delta S.pathMap) (delta (finalPath π r y hy U d)) _).trans S.motive_eq

variable {D' T' : Ordinary.{u}} {P' : δ X ⟶ D'} {z' : δ A ⟶ T'}
    {f' : T' ⟶ M} {g' : D' ⟶ U} {q' : T' ⟶ D'}
    (S' : Instance R a b x l m n f' g' P' q' z')
    (u : P ≫ g = P' ≫ g') (v : z ≫ f = z' ≫ f')

include h k u in
theorem motive_unique : S.motiveMap = S'.motiveMap :=
  applyAt_ext (k.paste_vert h) S.motive_base S'.motive_base
    ((S.read_motive h k).trans (u.trans (S'.read_motive h k).symm))

include h k u in
theorem under_unique : S.underMotive = S'.underMotive := by
  apply pullback.hom_ext
  · exact S.under_forget.trans S'.under_forget.symm
  · exact S.motive_first.w.trans
      ((congrArg (a ≫ ·) (S.motive_unique h k S' u)).trans S'.motive_first.w.symm)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance

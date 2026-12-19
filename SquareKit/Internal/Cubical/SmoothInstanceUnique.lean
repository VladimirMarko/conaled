import SquareKit.Internal.Cubical.SmoothMotiveParameter

/-! The datum determines the remaining parameter over the common
motive. The other two maps follow by pullback uniqueness. -/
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

variable {D' T' : Ordinary.{u}} {P' : δ X ⟶ D'} {z' : δ A ⟶ T'}
    {f' : T' ⟶ M} {g' : D' ⟶ U} {q' : T' ⟶ D'}
    (S' : Instance R a b x l m n f' g' P' q' z')
    (h : IsPullback m a π l) (k : IsPullback n b r m)
    (u : P ≫ g = P' ≫ g') (v : z ≫ f = z' ≫ f')

theorem read_datum :
    applyAt S.motive_first (i := datumCode π r y hy U) (q := d) S.parameter rfl = z ≫ f :=
  (read_argument S.motive_first (IsPullback.of_hasPullback _ _) rfl S.firstMap
    S.firstSquare.w rfl).symm.trans S.datum_eq

include h k u v in
theorem parameter_unique : S.parameter = S'.parameter := by
  have w := S.motive_unique h k S' u
  have t := S.under_unique h k S' u
  apply applyAt_ext S.motive_first (i := datumCode π r y hy U) (d := d) rfl w.symm
  refine S.read_datum.trans (v.trans ?_)
  have a : S'.firstMap ≫ toFirst π r y hy U d = S.underMotive := t.symm
  exact S'.datum_eq.symm.trans
    (read_argument S.motive_first (IsPullback.of_hasPullback _ _) w.symm S'.firstMap
      S'.firstSquare.w a)

include h k u v in
theorem first_unique : S.firstMap = S'.firstMap := by
  apply pullback.hom_ext
  · exact S.under_unique h k S' u
  · exact S.firstSquare.w.trans
      ((congrArg (a ≫ ·) (S.parameter_unique S' h k u v)).trans S'.firstSquare.w.symm)

include h k u in
theorem over_unique : S.overPath = S'.overPath := by
  apply pullback.hom_ext
  · exact S.path_forget.trans S'.path_forget.symm
  · exact S.motive_path.w.trans
      ((congrArg (b ≫ ·) (S.under_unique h k S' u)).trans S'.motive_path.w.symm)

include h k u v in
theorem path_unique : S.pathMap = S'.pathMap := by
  apply pullback.hom_ext
  · exact S.over_unique S' h k u
  · exact S.pathSquare.w.trans
      ((congrArg (b ≫ ·) (S.first_unique S' h k u v)).trans S'.pathSquare.w.symm)

include h k u v in
theorem images : S.value ≫ f = S'.value ≫ f' ∧ S.beta.post f = S'.beta.post f' := by
  constructor
  · exact S.value_eq.trans ((congrArg (fun p => delta p ≫ R.value)
      (S.path_unique S' h k u v)).trans S'.value_eq.symm)
  · exact S.beta_eq.trans ((congrArg (fun p => R.beta.reindex (delta p))
      (S.first_unique S' h k u v)).trans S'.beta_eq.symm)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance

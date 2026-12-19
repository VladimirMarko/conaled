import SquareKit.Internal.Cubical.SmoothMotiveApplication

/-! Factor a pulled leaf and keep both rule applications. On the
outer leaf the inner result still has an ordinary argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree
universe u
variable {A B C W Y X Z U : Ordinary.{u}} {i : A ⟶ B} {j : B ⟶ C} {p : C ⟶ W}
    {s : X ⟶ W} {v : Y ⟶ X} {f : Y ⟶ C} (k : IsPullback v f s p)
    {t : Z ⟶ Y} {n : Z ⟶ A} (e : IsPullback t n f (i ≫ j))

abbrev middle (f : Y ⟶ C) (j : B ⟶ C) := IsPullback.of_hasPullback f j
abbrev enter := (middle f j).lift t (n ≫ i) (by rw [e.w, Category.assoc])

theorem enter_square :
    IsPullback (enter e) n (pullback.snd f j) i :=
  e.of_right' (middle f j)

include k in
theorem parameter_square :
    IsPullback (pullback.fst f j ≫ v) (pullback.snd f j) s (j ≫ p) :=
  (middle f j).paste_horiz k

include k e in
theorem input_square :
    IsPullback (t ≫ v) n s (i ≫ j ≫ p) := by
  rw [← Category.assoc i]
  exact e.paste_horiz k

variable (I : Universal i (j ≫ p) (toUnit U)) (J : Universal j p (toUnit U))
    (b : Z ⟶ U)

structure TwoSteps (θ : Y ⟶ U) where
  first : Run (input_square k e) (parameter_square (j := j) k) I (toUnit _) b
  second : Run (parameter_square (j := j) k) k J (toUnit _) first.result.value
  result : θ = second.result.value

theorem exists_twoSteps : ∃ θ : Y ⟶ U, Nonempty (TwoSteps k e I J b θ) := by
  have l : enter e ≫ pullback.fst f j ≫ v = t ≫ v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ((middle f j).lift_fst _ _ _))
  obtain ⟨F⟩ := run (input_square k e) (parameter_square k) l (enter_square e).w I
    (θ := toUnit _) (z := b) (by
      apply NatTrans.ext; funext; exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  obtain ⟨G⟩ := run (parameter_square k) k rfl pullback.condition J
    (θ := toUnit _) (z := F.result.value) (by
      apply NatTrans.ext; funext; exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  exact ⟨_, ⟨⟨F, G, rfl⟩⟩⟩

variable {θ : Y ⟶ U} {k e I J b} (R : TwoSteps k e I J b θ)
theorem TwoSteps.outer :
    pullback.fst f j ≫ θ = R.first.result.value := by
  refine (congrArg (pullback.fst f j ≫ ·) R.result).trans ?_
  exact Run.compute _ _ rfl pullback.condition _ R.second

theorem TwoSteps.inner :
    enter e ≫ R.first.result.value = b := by
  refine Run.compute _ _ ?_ (enter_square e).w _ R.first
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ((middle f j).lift_fst _ _ _))

include R in
theorem TwoSteps.both : t ≫ θ = b := by
  have a : enter e ≫ pullback.fst f j = t := (middle f j).lift_fst _ _ _
  exact (congrArg (· ≫ θ) a.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (enter e ≫ ·) R.outer).trans R.inner))

end SquareKit.Cubical.SmoothModes.SectionSpace

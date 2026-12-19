import SquareKit.Internal.Cubical.SmoothTwoSteps

/-! Change parameters in both matches, keeping the first result
before supplying the ordinary argument of the second match. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace.TwoSteps
open CategoryTheory Limits IndexedTree
universe u
variable {A B C W U X Y Z X' Y' Z' X'' Y'' Z'' : Ordinary.{u}}
    {i : A ⟶ B} {j : B ⟶ C} {p : C ⟶ W}
    {s : X ⟶ W} {v : Y ⟶ X} {f : Y ⟶ C} {t : Z ⟶ Y} {n : Z ⟶ A}
    {s' : X' ⟶ W} {v' : Y' ⟶ X'} {f' : Y' ⟶ C} {t' : Z' ⟶ Y'} {n' : Z' ⟶ A}
    {s'' : X'' ⟶ W} {v'' : Y'' ⟶ X''} {f'' : Y'' ⟶ C} {t'' : Z'' ⟶ Y''} {n'' : Z'' ⟶ A}
    {k : IsPullback v f s p} {e : IsPullback t n f (i ≫ j)}
    {k' : IsPullback v' f' s' p} {e' : IsPullback t' n' f' (i ≫ j)}
    {k'' : IsPullback v'' f'' s'' p} {e'' : IsPullback t'' n'' f'' (i ≫ j)}

structure Change (k : IsPullback v f s p) (e : IsPullback t n f (i ≫ j))
    (k' : IsPullback v' f' s' p) (e' : IsPullback t' n' f' (i ≫ j)) where
  base : X' ⟶ X
  total : Y' ⟶ Y
  input : Z' ⟶ Z
  over : base ≫ s = s'
  parameter : total ≫ v = v' ≫ base
  target : total ≫ f = f'
  leaf : input ≫ t = t' ≫ total
  label : input ≫ n = n'

namespace Change
variable (a : Change k e k' e') (c : Change k' e' k'' e'')

abbrev mid : pullback f' j ⟶ pullback f j :=
  pullback.lift (pullback.fst f' j ≫ a.total) (pullback.snd f' j)
    (by rw [Category.assoc, a.target, pullback.condition])

theorem enter_mid : enter e' ≫ a.mid = a.input ≫ enter e := by
  apply pullback.hom_ext
  · rw [Category.assoc, mid, pullback.lift_fst, ← Category.assoc, enter, IsPullback.lift_fst,
      Category.assoc, enter, IsPullback.lift_fst, a.leaf]
  · rw [Category.assoc, mid, pullback.lift_snd, enter, IsPullback.lift_snd, Category.assoc,
      enter, IsPullback.lift_snd, ← Category.assoc, a.label]

def identity (k : IsPullback v f s p) (e : IsPullback t n f (i ≫ j)) : Change k e k e :=
  ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by simp, by simp, by simp⟩

theorem mid_id : (identity k e).mid = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [mid, identity]

def paste : Change k e k'' e'' where
  base := c.base ≫ a.base
  total := c.total ≫ a.total
  input := c.input ≫ a.input
  over := by rw [Category.assoc, a.over, c.over]
  parameter := by rw [Category.assoc, a.parameter, ← Category.assoc, c.parameter, Category.assoc]
  target := by rw [Category.assoc, a.target, c.target]
  leaf := by rw [Category.assoc, a.leaf, ← Category.assoc, c.leaf, Category.assoc]
  label := by rw [Category.assoc, a.label, c.label]

theorem mid_paste : (a.paste c).mid = c.mid ≫ a.mid := by
  apply pullback.hom_ext <;> simp [mid, paste]

variable {I : Universal i (j ≫ p) (toUnit U)} {O : Universal j p (toUnit U)}
    {b : Z ⟶ U} {θ : Y ⟶ U} {b' : Z' ⟶ U} {θ' : Y' ⟶ U}
    (R : TwoSteps k e I O b θ) (S : TwoSteps k' e' I O b' θ')

private theorem unit_unique {D E : Ordinary.{u}} (g : D ⟶ E) :
    g ≫ toUnit E = toUnit D := by
  apply NatTrans.ext
  funext
  exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm

theorem compare (l : a.input ≫ b = b') :
    S.first.result.value = a.mid ≫ R.first.result.value ∧ θ' = a.total ≫ θ := by
  have h : a.mid ≫ pullback.fst f j ≫ v = (pullback.fst f' j ≫ v') ≫ a.base := by
    rw [← Category.assoc, mid, pullback.lift_fst, Category.assoc, a.parameter, Category.assoc]
  have m : a.mid ≫ pullback.snd f j = pullback.snd f' j := pullback.lift_snd _ _ _
  have z : a.input ≫ t ≫ v = (t' ≫ v') ≫ a.base := by
    rw [← Category.assoc, a.leaf, Category.assoc, a.parameter, Category.assoc]
  have u := R.first.natural S.first a.over z a.label h m l (unit_unique _)
  exact ⟨u, S.result.trans ((R.second.natural S.second a.over h m a.parameter a.target
    u.symm (unit_unique _)).trans (congrArg (a.total ≫ ·) R.result.symm))⟩

theorem restrict :
    ∃ S : TwoSteps k' e' I O (a.input ≫ b) (a.total ≫ θ),
      S.first.result.value = a.mid ≫ R.first.result.value := by
  obtain ⟨θ', ⟨S⟩⟩ := exists_twoSteps k' e' I O (a.input ≫ b)
  obtain ⟨l, d⟩ := a.compare R S rfl
  subst θ'
  exact ⟨S, l⟩

theorem twice {d : Z'' ⟶ U} (l : (a.paste c).input ≫ b = d) :
    ∃ (F : TwoSteps k' e' I O (a.input ≫ b) (a.total ≫ θ))
      (G : TwoSteps k'' e'' I O d (c.total ≫ a.total ≫ θ)),
      G.first.result.value = c.mid ≫ F.first.result.value ∧
      G.first.result.value = (a.paste c).mid ≫ R.first.result.value ∧
      t'' ≫ c.total ≫ a.total ≫ θ = d := by
  obtain ⟨F, h⟩ := a.restrict R
  have z : c.input ≫ a.input ≫ b = d := (Category.assoc _ _ _).symm.trans l
  subst d
  obtain ⟨G, i⟩ := c.restrict F
  exact ⟨F, G, i, by rw [i, h, mid_paste, Category.assoc], G.both⟩

end Change
end SquareKit.Cubical.SmoothModes.SectionSpace.TwoSteps

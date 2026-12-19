import SquareKit.Internal.Cubical.SmoothRuleApplication

/-! Apply a rule to a supplied motive and branch. Compare applications
under simultaneous changes of the context and both arguments. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree
universe u
variable {A B W T U X : Ordinary.{u}} {i : A ⟶ B} {p : B ⟶ W} {q : T ⟶ U}

section
variable {Y : Ordinary.{u}} {b : Y ⟶ X} {d : Y ⟶ B} {r : X ⟶ W}
    (k : IsPullback b d r p)
    (m : X ⟶ (space p (toUnit _) (toUnit U)).left)
    (h : m ≫ motives p U = r)

abbrev atParameter {Z : Ordinary.{u}} {s : Z ⟶ W} (m : X ⟶ Z) (h : m ≫ s = r) := pullback.lift (b ≫ m) d
  (show (b ≫ m) ≫ s = d ≫ p by rw [Category.assoc, h, k.w])

theorem represented {Z : Ordinary.{u}} {s : Z ⟶ W} (m : X ⟶ Z) (h : m ≫ s = r) :
    IsPullback b (atParameter k m h) m (pullback.fst s p) :=
  IsPullback.of_bot (by rw [h, atParameter, pullback.lift_snd]; exact k)
    (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

theorem read_motive :
    atParameter k m h ≫ motive p U = atSquare k m h := by
  let l := IsPullback.of_hasPullback (motives p U) p
  have z : l.isoPullback.hom = 𝟙 _ := by apply pullback.hom_ext <;> simp
  have a : atSquare l (𝟙 (space p (toUnit _) (toUnit U)).left) (Category.id_comp _) =
      motive p U := by
    rw [atSquare, z, Category.id_comp]
    rfl
  have t := atSquare_pre l k m (atParameter k m h) h (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (𝟙 _) (show 𝟙 _ ≫ display p (toUnit _) (toUnit U) = motives p U from Category.id_comp _)
  rw [a] at t
  exact t.symm.trans (atSquare_congr k k _ _ rfl (Category.comp_id _))

end

section
variable {D Y : Ordinary.{u}} {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B} {r : X ⟶ W}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    {j : D ⟶ Y} (l : j ≫ b = a) (w : j ≫ d = c ≫ i)
    (V : Universal i p q)
    {θ : Y ⟶ U} {z : D ⟶ T}

abbrev motiveSpace (p : B ⟶ W) (U : Ordinary.{u}) := (space p (toUnit _) (toUnit U)).left

theorem branch_square {Z : Ordinary.{u}} {s : Z ⟶ W} (m : X ⟶ Z) (h : m ≫ s = r) :
    IsPullback a (atParameter e m h) m (restrictions s i p ≫ pullback.fst s p) := by
  rw [restrictions, pullback.lift_fst]
  exact represented e m h

structure Run (θ : Y ⟶ U) (z : D ⟶ T) where
  parameter : X ⟶ motiveSpace p U
  over : parameter ≫ motives p U = r
  code : atParameter k parameter over ≫ motive p U = θ
  result : Application (branch_square e parameter over) (represented k parameter over) V.extension z

variable (J : Run e k V θ z)
include l w in
theorem branch_map {Z : Ordinary.{u}} {s : Z ⟶ W} (m : X ⟶ Z) (h : m ≫ s = r) :
    j ≫ atParameter k m h = atParameter e m h ≫ restrictions s i p := by
  apply pullback.hom_ext <;> simp [restrictions, atParameter, w]
  rw [← Category.assoc, l]

include l w in
theorem run (u : z ≫ q = j ≫ θ) : Nonempty (Run e k V θ z) := by
  obtain ⟨m, h, t⟩ := atSquare_exists (i := toUnit _) (q := toUnit U) k θ
    (by apply NatTrans.ext; funext; exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  have v := (read_motive k m h).trans t
  have g : z ≫ q = atParameter e m h ≫ restrictions (motives p U) i p ≫ motive p U := by
    rw [u, ← v, ← Category.assoc, branch_map e k l w, Category.assoc]
  obtain ⟨R⟩ := apply_rule V.extension (branch_square e m h) (represented k m h) g
  exact ⟨⟨m,h,v,R⟩⟩

theorem Run.output : J.result.value ≫ q = θ :=
  (Application.over _ _ _ J.result).trans J.code

include l w in
theorem Run.compute : j ≫ J.result.value = z :=
  Application.strict _ _ _ l (branch_map e k l w _ J.over) _

variable {D' Y' X' : Ordinary.{u}} {a' : D' ⟶ X'} {b' : Y' ⟶ X'} {c' : D' ⟶ A}
    {d' : Y' ⟶ B} {r' : X' ⟶ W} {e' : IsPullback a' c' r' (i ≫ p)} {k' : IsPullback b' d' r' p}
    {z' : D' ⟶ T} {θ' : Y' ⟶ U} (J' : Run e' k' V θ' z')
    {f : X' ⟶ X} {g : D' ⟶ D} {v : Y' ⟶ Y} (o : f ≫ r = r')
    (h₁ : g ≫ a = a' ≫ f) (h₂ : g ≫ c = c') (u₁ : v ≫ b = b' ≫ f) (u₂ : v ≫ d = d')
    (overInput : g ≫ z = z') (overMotive : v ≫ θ = θ')
variable {V e k}

include o u₁ u₂ overMotive in
theorem Run.parameter_pre : f ≫ J.parameter = J'.parameter := by
  apply atSquare_ext k' ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) J.over).trans o)) J'.over
  rw [atSquare_pre k k' f v o u₁ u₂ _ J.over, ← read_motive, ← read_motive, J.code, J'.code, overMotive]

include o u₁ u₂ h₁ h₂ overMotive overInput in
theorem Run.natural : J'.result.value = v ≫ J.result.value := by
  have t := J.parameter_pre J' o u₁ u₂ overMotive
  refine J.result.natural J'.result t h₁ ?_ u₁ ?_ overInput
  · apply pullback.hom_ext
    · simp only [atParameter, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, h₁, Category.assoc, t]
    · simp [atParameter, h₂]
  · apply pullback.hom_ext
    · simp only [atParameter, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, u₁, Category.assoc, t]
    · simp [atParameter, u₂]
end
end SquareKit.Cubical.SmoothModes.SectionSpace

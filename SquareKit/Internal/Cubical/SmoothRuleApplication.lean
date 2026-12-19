import SquareKit.Internal.Cubical.SmoothExtensionRule

/-! Represent a branch on any given pullback. Evaluate the rule there
and compare its parameter and result along maps of such squares. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits IndexedTree
universe u
variable {A B W T U X : Ordinary.{u}} {i : A ⟶ B} {p : B ⟶ W} {P : B ⟶ U} {q : T ⟶ U}
    (R : ExtensionRule i p P q)

variable {D Y Z : Ordinary.{u}} {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B} {r : X ⟶ W}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    {j : D ⟶ Y} (l : j ≫ b = a) (w : j ≫ d = c ≫ i)

include l w in
theorem ExtensionRule.on_branch (v : Over.mk r ⟶ branchObject i p P q) :
    j ≫ atSquare k (v ≫ R.sectionMap).left (Over.w _) = atSquare e v.left (Over.w _) := by
  have b₁ : j ≫ k.isoPullback.hom = e.isoPullback.hom ≫ restrictions r i p := by
    apply pullback.hom_ext <;> simp [restrictions, l, w]
  change j ≫ k.isoPullback.hom ≫ (read p P q (Over.mk r) (v ≫ R.sectionMap)).val =
    e.isoPullback.hom ≫ (read (i ≫ p) (i ≫ P) q (Over.mk r) v).val
  rw [← Category.assoc, b₁, Category.assoc]
  exact congrArg (e.isoPullback.hom ≫ ·) (R.beta v)

structure Application (R : ExtensionRule i p P q) (z : D ⟶ T) where
  parameter : Over.mk r ⟶ branchObject i p P q
  input : atSquare e parameter.left (Over.w _) = z
  value : Y ⟶ T
  output : value = atSquare k (parameter ≫ R.sectionMap).left (Over.w _)

variable {z : D ⟶ T}
theorem apply_rule (t : z ≫ q = c ≫ i ≫ P) :
    Nonempty (Application e k R z) := by
  obtain ⟨v, h, g⟩ := atSquare_exists e z t
  exact ⟨⟨Over.homMk v h, g, _, rfl⟩⟩

variable (J : Application e k R z)
include l w in
theorem Application.strict : j ≫ J.value = z := by
  rw [J.output, R.on_branch e k l w, J.input]

theorem Application.over : J.value ≫ q = d ≫ P := by
  rw [J.output]
  exact atSquare_over k _ _

variable {D' Y' X' : Ordinary.{u}} {a' : D' ⟶ X'} {b' : Y' ⟶ X'} {c' : D' ⟶ A}
    {d' : Y' ⟶ B} {r' : X' ⟶ W} (e' : IsPullback a' c' r' (i ≫ p)) (k' : IsPullback b' d' r' p)
    {z' : D' ⟶ T} (J' : Application e' k' R z')
    {f : X' ⟶ X} {g : D' ⟶ D} {v : Y' ⟶ Y} (overBase : f ≫ r = r')
    (h₁ : g ≫ a = a' ≫ f) (h₂ : g ≫ c = c') (u₁ : v ≫ b = b' ≫ f) (u₂ : v ≫ d = d')
    (overInput : g ≫ z = z')

variable {R e k e' k'}
include overBase h₁ h₂ overInput in
theorem Application.parameter_pre : J'.parameter.left = f ≫ J.parameter.left := by
  apply atSquare_ext e' (Over.w _)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Over.w J.parameter)).trans overBase))
  rw [J'.input, atSquare_pre e e' f g overBase h₁ h₂, J.input, overInput]
  exact Over.w J.parameter

include overBase h₁ h₂ u₁ u₂ overInput in
theorem Application.natural : J'.value = v ≫ J.value := by
  have h : (J'.parameter ≫ R.sectionMap).left = f ≫ (J.parameter ≫ R.sectionMap).left := by
    rw [Over.comp_left, J.parameter_pre J' overBase h₁ h₂ overInput, Category.assoc]
    rfl
  rw [J'.output, J.output]
  refine Eq.trans ?_ (atSquare_pre k k' f v overBase u₁ u₂ _ (Over.w (J.parameter ≫ R.sectionMap)))
  exact atSquare_congr _ _ _ _ rfl h

end SquareKit.Cubical.SmoothModes.SectionSpace

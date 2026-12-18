import SquareKit.Internal.EntailmentModel

/-! A composable pair is a retract of a square. Read the top and right
edges. The two adjoints fill the omitted corner with the first or last
vertex respectively. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Internal.Entailment
open CategoryTheory Limits
universe u v
variable (B : Type u) [Category.{v} B]

abbrev Chain := Comma (Arrow.rightFunc : Arrow B ⥤ B) (𝟭 B)

def path : Arrow (Arrow B) ⥤ Chain B where
  obj X := ⟨X.left, X.right.right, X.hom.right⟩
  map {X Y} f := {
    left := f.left
    right := f.right.right
    w := congrArg Arrow.Hom.right (Arrow.w f) }

def early : Chain B ⥤ Arrow (Arrow B) where
  obj X := Arrow.mk (Arrow.homMk (𝟙 X.left.left) (show X.left.right ⟶ X.right from X.hom)
    (f := X.left) (g := Arrow.mk (X.left.hom ≫ X.hom)) (by simp))
  map {X Y} f := Arrow.homMk f.left (Arrow.homMk f.left.left f.right (by
    change _ ≫ Y.left.hom ≫ Y.hom = (X.left.hom ≫ X.hom) ≫ _
    rw [← Category.assoc, Arrow.w, Category.assoc, Category.assoc]
    exact congrArg (fun k => X.left.hom ≫ k) f.w)) (by
      apply Arrow.hom_ext
      · simp
      · exact f.w)
  map_id _ := by apply Arrow.hom_ext; rfl; apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Arrow.hom_ext; rfl; apply Arrow.hom_ext <;> rfl

def late : Chain B ⥤ Arrow (Arrow B) where
  obj X := Arrow.mk (Arrow.homMk (X.left.hom ≫ X.hom) (show X.left.right ⟶ X.right from X.hom)
    (f := X.left) (g := Arrow.mk (𝟙 X.right)) (by simp))
  map {X Y} f := Arrow.homMk f.left ((ArrowGeometry.diagonal B).map f.right) (by
    apply Arrow.hom_ext
    · change _ ≫ Y.left.hom ≫ Y.hom = (X.left.hom ≫ X.hom) ≫ _
      rw [← Category.assoc, Arrow.w f.left, Category.assoc, Category.assoc]
      exact congrArg (fun k => X.left.hom ≫ k) f.w
    · exact f.w)
  map_id _ := by apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Arrow.hom_ext <;> rfl

theorem retract : early B ⋙ path B = 𝟭 _ := rfl

def earlyAdj : early B ⊣ path B :=
  Adjunction.mkOfUnitCounit {
    unit := 𝟙 _
    counit := {
      app X := Arrow.homMk (𝟙 X.left) (Arrow.homMk X.hom.left (𝟙 X.right.right)
        (by simp [early, path])) (by apply Arrow.hom_ext <;> simp [early, path])
      naturality := by
        intro X Y f
        apply Arrow.hom_ext
        · simp [early, path]
        · apply Arrow.hom_ext
          · have h := congrArg Arrow.Hom.left (Arrow.w f); exact h
          · simp [early, path] }
    left_triangle := by ext <;> simp [early, path]
    right_triangle := by ext <;> simp [early, path] }

def lateAdj : path B ⊣ late B :=
  Adjunction.mkOfUnitCounit {
    unit := {
      app X := Arrow.homMk (𝟙 X.left) (Arrow.homMk X.right.hom (𝟙 X.right.right)
        (by simp [late, path])) (by
          apply Arrow.hom_ext
          · simp [late, path]
          · simp [late, path])
      naturality := by
        intro X Y f
        apply Arrow.hom_ext
        · simp [late, path]
        · apply Arrow.hom_ext
          · exact Arrow.w f.right
          · simp [late, path] }
    counit := 𝟙 _
    left_triangle := by ext <;> simp [late, path]
    right_triangle := by ext <;> simp [late, path, ArrowGeometry.diagonal] }

variable [HasFiniteLimits B]
private theorem chainFst {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ Chain B) :
    PreservesLimit K (Comma.fst Arrow.rightFunc (𝟭 B)) :=
  preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit K (limit.isLimit _) (limit.isLimit _))
    (limit.isLimit _)

private theorem chainSnd {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ Chain B) :
    PreservesLimit K (Comma.snd Arrow.rightFunc (𝟭 B)) :=
  preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit K (limit.isLimit _) (limit.isLimit _))
    (limit.isLimit _)


def inclusion : GeometricMorphism (Chain B) (Arrow (Arrow B)) where
  inverseImage := path B
  directImage := late B
  adjunction := lateAdj B
  preservesFiniteLimits := by
    have := (earlyAdj B).isRightAdjoint
    infer_instance

def collapse : GeometricMorphism (Arrow (Arrow B)) (Chain B) where
  inverseImage := early B
  directImage := path B
  adjunction := earlyAdj B
  preservesFiniteLimits := {
    preservesFiniteLimits J := {
      preservesLimit := fun {K} => {
        preserves := fun {c} hc => ⟨by
          have := chainFst B K
          have := chainSnd B K
          apply Comma.fstSndJointlyReflectLimit
          · exact isLimitOfPreserves (Comma.fst Arrow.rightFunc (𝟭 B)) hc
          · apply Comma.fstSndJointlyReflectLimit
            · have h := isLimitOfPreserves Arrow.leftFunc
                (isLimitOfPreserves (Comma.fst Arrow.rightFunc (𝟭 B)) hc)
              exact h
            · exact isLimitOfPreserves (Comma.snd Arrow.rightFunc (𝟭 B)) hc⟩ } } }

variable [HasInitial B]

def projection : GeometricMorphism (Chain B) B :=
  (inclusion B).comp ((ArrowGeometry.projection (Arrow B)).comp (ArrowGeometry.projection B))

end SquareKit.Internal.Entailment

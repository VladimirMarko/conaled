import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Represent paths with variable ends in a slice. A homotopy fiber
records the source and a path starting at its image. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Box PathStart
universe u
variable {W : Ordinary.{u}} {S T B : Over W}

def under (g : T ⟶ S) : cylinderOver T ⟶ cylinderOver S :=
  Over.homMk (cylinderMap g.left) (congrArg (parameter (Extent.top T.left) ≫ ·) (Over.w g))

@[reassoc] theorem endpoint_under (g : T ⟶ S) (b : Bool) :
    endpoint T b ≫ under g = g ≫ endpoint S b := rfl

@[reassoc] theorem under_forget (g : T ⟶ S) :
    under g ≫ forget S = forget T ≫ g := rfl

@[reassoc] theorem endpoint_forget (S : Over W) (b : Bool) :
    endpoint S b ≫ forget S = 𝟙 _ := rfl

@[reassoc] theorem under_comp {U : Over W} (g : T ⟶ S) (h : S ⟶ U) :
    under (g ≫ h) = under g ≫ under h := rfl

theorem under_id (S : Over W) : under (𝟙 S) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  exact Side.ext rfl rfl

abbrev freePaths (B : Over W) :=
  space (parameter (Extent.top W)) (parameter (Extent.top W)) B.hom

def parameterIso (S : Over W) :
    (cylinderOver S).left ≅ pullback S.hom (parameter (Extent.top W)) :=
  (cylinder_square S.hom).flip.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)

@[reassoc (attr := simp)] theorem parameterIso_fst (S : Over W) :
    (parameterIso S).hom ≫ pullback.fst _ _ = parameter (Extent.top S.left) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)] theorem parameterIso_snd (S : Over W) :
    (parameterIso S).hom ≫ pullback.snd _ _ = cylinderMap S.hom :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

def trace (S B : Over W) : (S ⟶ freePaths B) ≃ (cylinderOver S ⟶ B) :=
  (read _ _ _ S).trans {
    toFun := fun x => Over.homMk ((parameterIso S).hom ≫ x.val) (by
      rw [Category.assoc, x.property, ← pullback.condition, parameterIso_fst_assoc]
      rfl)
    invFun := fun y => ⟨(parameterIso S).inv ≫ y.left, by
      rw [Category.assoc, Iso.inv_comp_eq, ← pullback.condition, parameterIso_fst_assoc, Over.w]
      rfl⟩
    left_inv := fun x => Subtype.ext (Iso.inv_hom_id_assoc _ _)
    right_inv := fun y => Over.OverMorphism.ext (Iso.hom_inv_id_assoc _ _) }

theorem trace_pre (g : T ⟶ S) (x : S ⟶ freePaths B) :
    trace _ _ (g ≫ x) = under g ≫ trace _ _ x := by
  let p := parameter (Extent.top W)
  have h : (parameterIso T).hom ≫ ((Over.pullback p).map g).left =
      (under g).left ≫ (parameterIso S).hom := by
    apply pullback.hom_ext
    · simp [Over.pullback, p]
      rfl
    · simp [Over.pullback, p]
      exact (congrArg cylinderMap (Over.w g).symm).trans (cylinderMap_comp _ _)
  apply Over.OverMorphism.ext
  change (parameterIso T).hom ≫ (read p p B.hom T (g ≫ x)).val =
    (under g).left ≫ (parameterIso S).hom ≫ (read p p B.hom S x).val
  rw [read_pre, ← Category.assoc, h, Category.assoc]

def atEnd (B : Over W) (b : Bool) : freePaths B ⟶ B :=
  endpoint _ b ≫ trace _ _ (𝟙 _)

theorem atEnd_apply (x : S ⟶ freePaths B) (b : Bool) :
    x ≫ atEnd B b = endpoint S b ≫ trace S B x := by
  rw [atEnd, ← Category.assoc, ← endpoint_under, Category.assoc, ← trace_pre, Category.comp_id]

def constant (B : Over W) : B ⟶ freePaths B :=
  (trace _ _).symm (forget B)

theorem constant_atEnd (B : Over W) (b : Bool) : constant B ≫ atEnd B b = 𝟙 _ := by
  rw [atEnd_apply, constant, Equiv.apply_symm_apply, endpoint_forget]

variable {E : Over W} (r : E ⟶ B)
abbrev fiber := pullback r (atEnd B false)
abbrev source : fiber r ⟶ E := pullback.fst _ _
abbrev witness : fiber r ⟶ freePaths B := pullback.snd _ _
abbrev target : fiber r ⟶ B := witness r ≫ atEnd B true

def center (s : B ⟶ E) (e : s ≫ r = 𝟙 _) : B ⟶ fiber r :=
  pullback.lift s (constant B) (e.trans (constant_atEnd B false).symm)

theorem center_target (s : B ⟶ E) (e : s ≫ r = 𝟙 _) : center r s e ≫ target r = 𝟙 _ := by
  unfold center target witness
  rw [pullback.lift_snd_assoc, constant_atEnd]

def path (r : E ⟶ B) : cylinderOver (fiber r) ⟶ B :=
  trace _ _ (witness r)

theorem path_zero : endpoint _ false ≫ path r = source r ≫ r :=
  (atEnd_apply _ _).symm.trans pullback.condition.symm

theorem path_one : endpoint _ true ≫ path r = target r := (atEnd_apply _ _).symm


/-- A generalized fiber element remembers the whole path, including
its dependence on the parameters. The target is its far endpoint. -/
def fiberEquiv (S : Over W) :
    (S ⟶ fiber r) ≃ {z : (S ⟶ E) × (cylinderOver S ⟶ B) // z.1 ≫ r = endpoint _ false ≫ z.2} where
  toFun x := ⟨(x ≫ source r, trace _ _ (x ≫ witness r)), by
    dsimp only
    rw [← atEnd_apply, Category.assoc, Category.assoc]
    exact congrArg (x ≫ ·) pullback.condition⟩
  invFun z := pullback.lift z.val.1 ((trace _ _).symm z.val.2) (by
    rw [atEnd_apply, Equiv.apply_symm_apply]
    exact z.property)
  left_inv x := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans ((trace _ _).symm_apply_apply _)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact pullback.lift_fst _ _ _
    · exact (congrArg (trace _ _) (pullback.lift_snd _ _ _)).trans ((trace _ _).apply_symm_apply _)

theorem fiberEquiv_target (x : S ⟶ fiber r) :
    x ≫ target r = endpoint _ true ≫ (fiberEquiv r S x).val.2 :=
  (Category.assoc _ _ _).symm.trans (atEnd_apply _ _)

end SquareKit.Cubical.SmoothModes.SectionSpace

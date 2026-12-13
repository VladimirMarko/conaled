import SquareKit.TensorPullback
import SquareKit.WeilPresentation
import Applications.Orbifolds.ProductTangent

/-! Based lifting against the formal product of lines, tested on presented
square-zero thickenings of the point. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.FormalTangents
open CategoryTheory SquareKit SmoothAlgebra SmoothPresentationSite EuclideanOpen
open FormalOpen ProductTangent

abbrev point := ordinary.obj (full 0)
abbrev line := ordinary.obj (full 1)

variable (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℝᵐᵒᵖ V] [IsCentralScalar ℝ V]

def squareZero : Nilpotent.Augmentation (TrivSqZeroExt ℝ V) where
  residue := TrivSqZeroExt.fstHom _ _ _
  order := 1
  nilpotent := by
    apply bot_unique
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    apply Ideal.mem_bot.mpr
    apply TrivSqZeroExt.ext <;> simp [ha, hb]

variable [Module.Finite ℝ V]

def presentation : Coordinates (TrivSqZeroExt ℝ V) := by
  let e : (ℝ × V) ≃ₗ[ℝ] TrivSqZeroExt ℝ V :=
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => (x.fst,x.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI := Module.Finite.equiv e
  exact Coordinates.choose (squareZero V)

abbrev stage := (presentation V).chart (squareZero V)
def origin : point ⟶ stage V := adj.counit.app (stage V)

abbrev value : (stage V ⟶ line) ≃ TrivSqZeroExt ℝ V :=
  (presentation V).points (squareZero V)

variable {V} {W : Type} [AddCommGroup W] [Module ℝ W] [Module ℝᵐᵒᵖ W]
    [IsCentralScalar ℝ W] [Module.Finite ℝ W]

def change (L : V →ₗ[ℝ] W) : stage W ⟶ stage V :=
  (presentation V).pull (squareZero V) (presentation W) (squareZero W) (TrivSqZeroExt.map L)

theorem value_change (L : V →ₗ[ℝ] W) (x : stage V ⟶ line) :
    value W (change L ≫ x) = TrivSqZeroExt.map L (value V x) :=
  Coordinates.points_pull _ _ _ _ _ _

theorem origin_change (L : V →ₗ[ℝ] W) : origin W ≫ change L = origin V := by
  apply (FormalOpen.homEquiv (full 0) (stage V)).injective
  apply EuclideanOpen.toSiteFullyFaithful.map_injective
  apply Quiver.Hom.unop_inj
  apply (fullHomEquiv 0 (code (full 0))).injective
  exact Subsingleton.elim _ _

/-- The finite tuple of generators detects arrows from every test chart. -/
def component (X : Formal) (i : Fin X.algebra.arity) : X ⟶ line :=
  (lineEquiv X).symm (Presentation.projection X.algebra.equations (generator i))

theorem component_ext {X Y : Formal} {f g : Y ⟶ X}
    (h : ∀ i, f ≫ component X i = g ≫ component X i) : f = g := by
  apply InducedCategory.homEquiv.injective
  apply Quiver.Hom.unop_inj
  apply Quotient.unique
  apply hom_ext_generators
  intro i
  have e := congrArg (lineEquiv Y) (h i)
  rw [line_comp, line_comp, component, Equiv.apply_symm_apply] at e
  exact e

variable {ι : Type*} {X : Formal} (p : ι → (X ⟶ line)) (o : point ⟶ X)

/-- The prescribed lift lies over the given chart point and realizes every coordinate. -/
def Lifts (x : Fiber ι V) (u : stage V ⟶ X) : Prop :=
  origin V ≫ u = o ∧ ∀ i, value V (u ≫ p i) = x.val i

theorem lifts_change {x : Fiber ι V} {u : stage V ⟶ X}
    (h : Lifts p o x u) (L : V →ₗ[ℝ] W) : Lifts p o (restrict L x) (change L ≫ u) := by
  constructor
  · rw [← Category.assoc, origin_change, h.1]
  · intro i
    rw [Category.assoc, value_change, h.2]
    rfl

/-- Keep the infinitesimal coefficient of each generator. The point itself need not be zero. -/
def velocity (u : stage V ⟶ X) : Fiber (Fin X.algebra.arity) V :=
  (coordinates _ _).symm (fun i => (value V (u ≫ component X i)).snd)

theorem velocity_change (u : stage V ⟶ X) (L : V →ₗ[ℝ] W) :
    restrict L (velocity u) = velocity (change L ≫ u) := by
  apply (coordinates _ _).injective
  funext i
  rw [coordinates_restrict, velocity, velocity, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, Category.assoc, value_change, TrivSqZeroExt.snd_map]

theorem velocity_ext {u v : stage V ⟶ X} (h : velocity u = velocity v)
    (h0 : change (0 : V →ₗ[ℝ] ℝ) ≫ u = change 0 ≫ v) : u = v := by
  apply component_ext
  intro i
  apply (value V).injective
  apply TrivSqZeroExt.ext
  · have e := congrArg (fun k => value ℝ (k ≫ component X i)) h0
    simp only [Category.assoc, value_change] at e
    exact (TrivSqZeroExt.fst_map _ _).symm.trans
      ((congrArg TrivSqZeroExt.fst e).trans (TrivSqZeroExt.fst_map _ _))
  · exact congrFun ((coordinates _ _).symm.injective h) i

omit [Module.Finite ℝ V] in
private theorem restrict_zero (x : Fiber ι V) : restrict (0 : V →ₗ[ℝ] ℝ) x = 0 := by
  apply (coordinates _ _).injective
  funext i
  rw [coordinates_restrict, map_zero]
  rfl

/-- Existence on the two-direction stage and uniqueness on dual numbers alone
would already force an impossible injection on tangent spaces. -/
theorem no_based_lifts [Infinite ι]
    (one : ∀ x : Fiber ι ℝ, ∃! u, Lifts p o x u)
    (two : ∀ x : Fiber ι (ℝ × ℝ), ∃ u, Lifts p o x u) : False := by
  choose f hf using fun x => (one x).exists
  choose g hg using two
  have natural {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℝᵐᵒᵖ V]
      [IsCentralScalar ℝ V] [Module.Finite ℝ V] {x : Fiber ι V} {u : stage V ⟶ X}
      (h : Lifts p o x u) (L : V →ₗ[ℝ] ℝ) :
      change L ≫ u = f (restrict L x) :=
    (one _).unique (lifts_change p o h L) (hf _)
  have compat {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℝᵐᵒᵖ V]
      [IsCentralScalar ℝ V] [Module.Finite ℝ V] {x : Fiber ι V} {u : stage V ⟶ X}
      (h : Lifts p o x u) (L : V →ₗ[ℝ] ℝ) :
      restrict L (velocity u) = velocity (f (restrict L x)) := by
    rw [velocity_change, natural h]
  apply no_finite_chart (fun x => velocity (f x)) (fun x => velocity (g x))
    (fun x => Prod.ext (compat (hg x) _) (compat (hg x) _))
    (fun x => compat (hg x) _) (fun _ x => compat (hf x) _)
  intro x y h
  have e : f x = f y := velocity_ext h (by
    rw [natural (hf x), natural (hf y), restrict_zero, restrict_zero])
  apply Subtype.ext
  funext i
  exact (hf x).2 i |>.symm.trans (e.symm ▸ (hf y).2 i)

/-- Restriction along the actual closed point reads the scalar coefficient. -/
theorem value_origin (x : stage V ⟶ line) :
    lineEquiv point (origin V ≫ x) =
      algebraMap ℝ (Carrier (code (full 0))) (value V x).fst := by
  refine (line_comp (origin V) x).trans ?_
  exact congrArg (fun k => smoothMap (Quiver.Hom.unop k) (lineEquiv (stage V) x))
    (counit (stage V))

abbrev residue := TrivSqZeroExt.fstHom ℝ ℝ ℝ
abbrev leftAxis := TrivSqZeroExt.map (LinearMap.fst ℝ ℝ ℝ)
abbrev rightAxis := TrivSqZeroExt.map (LinearMap.snd ℝ ℝ ℝ)

theorem axes_commute : residue.comp leftAxis = residue.comp rightAxis := by
  apply AlgHom.ext
  intro x
  exact (TrivSqZeroExt.fst_map _ x).trans (TrivSqZeroExt.fst_map _ x).symm

/-- The two directions share a scalar and have zero mixed product. -/
theorem axes_pullback : Function.Bijective (TensorPullback.comparison axes_commute) := by
  constructor
  · intro x y h
    have h₁ : leftAxis x = leftAxis y := congrArg (fun z => z.val.1) h
    have h₂ : rightAxis x = rightAxis y := congrArg (fun z => z.val.2) h
    apply TrivSqZeroExt.ext
    · simpa [leftAxis] using congrArg TrivSqZeroExt.fst h₁
    · apply Prod.ext
      · simpa [leftAxis] using congrArg TrivSqZeroExt.snd h₁
      · simpa [rightAxis] using congrArg TrivSqZeroExt.snd h₂
  · rintro ⟨⟨x,y⟩,h⟩
    change x.fst = y.fst at h
    refine ⟨⟨x.fst, x.snd, y.snd⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply TrivSqZeroExt.ext
      · exact TrivSqZeroExt.fst_map _ _
      · exact TrivSqZeroExt.snd_map _ _
    · apply TrivSqZeroExt.ext
      · exact (TrivSqZeroExt.fst_map _ _).trans h
      · exact TrivSqZeroExt.snd_map _ _

private theorem same_scalar {x y : stage ℝ ⟶ line}
    (h : origin ℝ ≫ x = origin ℝ ≫ y) : (value ℝ x).fst = (value ℝ y).fst := by
  have e := congrArg (lineEquiv point) h
  rw [value_origin, value_origin] at e
  let k := (Localization.realPoints (full 0).defining).symm ((fullPoints 0).symm 0)
  exact (k.map_scalar _).symm.trans ((congrArg k e).trans (k.map_scalar _))

/-- Unique gluing along the two axes for arbitrary products of represented lines.
Compatibility is tested at the actual closed point, without fixing its value. -/
theorem glue_axes (x y : ι → (stage ℝ ⟶ line))
    (h : ∀ i, origin ℝ ≫ x i = origin ℝ ≫ y i) :
    ∃! z : ι → (stage (ℝ × ℝ) ⟶ line),
      (∀ i, change (LinearMap.fst ℝ ℝ ℝ) ≫ z i = x i) ∧
      (∀ i, change (LinearMap.snd ℝ ℝ ℝ) ≫ z i = y i) := by
  let e := Equiv.ofBijective _ axes_pullback
  let w (i : ι) : residue.pullback residue :=
    ⟨(value ℝ (x i), value ℝ (y i)), same_scalar (h i)⟩
  let z (i : ι) := (value (ℝ × ℝ)).symm (e.symm (w i))
  have eq (i : ι) : e (value _ (z i)) = w i := by
    unfold z
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro i
    apply (value ℝ).injective
    rw [value_change]
    exact congrArg (fun u => u.val.1) (eq i)
  · intro i
    apply (value ℝ).injective
    rw [value_change]
    exact congrArg (fun u => u.val.2) (eq i)
  · intro t ht
    funext i
    apply (value _).injective
    apply e.injective
    rw [eq]
    exact Subtype.ext (Prod.ext
      ((value_change _ _).symm.trans (congrArg (value ℝ) (ht.1 i)))
      ((value_change _ _).symm.trans (congrArg (value ℝ) (ht.2 i))))

end Orbifolds.FormalTangents

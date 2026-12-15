import Applications.Orbifolds.FormalTangents

/-! Independent dual directions and their restriction to the square-zero axes. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.MixedProbe
open CategoryTheory SquareKit SmoothAlgebra FormalOpen FormalTangents

abbrev W := DualNumber (DualNumber ℝ)
abbrev Axes := TrivSqZeroExt ℝ (ℝ × ℝ)

def first : W := TrivSqZeroExt.inl DualNumber.eps
def second : W := DualNumber.eps
def mixed (a : ℝ) : W := TrivSqZeroExt.inr (TrivSqZeroExt.inr a)

def forget : W →ₐ[ℝ] Axes where
  toFun x := ⟨x.fst.fst,x.fst.snd,x.snd.fst⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · apply Prod.ext
      · rfl
      · rfl
  commutes' _ := rfl

private def split : W ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun x := ((x.fst.fst,x.fst.snd),x.snd.fst,x.snd.snd)
  invFun x := ⟨⟨x.1.1,x.1.2⟩,⟨x.2.1,x.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mixed_mul (x y : W) : (x*y).snd.snd =
    x.fst.fst*y.snd.snd + y.snd.fst*x.fst.snd +
      (x.snd.fst*y.fst.snd + y.fst.fst*x.snd.snd) := by
  simp [TrivSqZeroExt.snd_mul, mul_comm, add_comm, add_assoc]

theorem fiber (a : Axes) (c : ℝ) :
    ∃! x : W, forget x = a ∧ x.snd.snd = c := by
  refine ⟨⟨⟨a.fst,a.snd.1⟩,⟨a.snd.2,c⟩⟩,⟨rfl,rfl⟩,?_⟩
  rintro x ⟨rfl,rfl⟩
  rfl

theorem onto : Function.Surjective forget := fun a =>
  (fiber a 0).exists.imp fun _ h => h.1

theorem kernel (x : W) : forget x = 0 ↔ x = mixed x.snd.snd := by
  constructor
  · intro h
    exact (fiber 0 x.snd.snd).unique ⟨h,rfl⟩ ⟨rfl,rfl⟩
  · intro h
    exact (congrArg forget h).trans rfl

def scalar : W →ₐ[ℝ] ℝ := (squareZero (ℝ × ℝ)).residue.comp forget

private theorem two : RingHom.ker scalar * RingHom.ker scalar ≤ RingHom.ker forget := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change (forget x).fst = 0 at hx
  change (forget y).fst = 0 at hy
  change forget (x*y) = 0
  rw [map_mul]
  apply TrivSqZeroExt.ext <;> simp [hx,hy]

def augmentation : Nilpotent.Augmentation W where
  residue := scalar
  order := 2
  nilpotent := by
    apply bot_unique
    rw [pow_succ,pow_two]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    have k := (kernel x).mp (two hx)
    change y.fst.fst = 0 at hy
    apply Ideal.mem_bot.mpr
    rw [k]
    apply TrivSqZeroExt.ext
    · simp [mixed]
    · apply TrivSqZeroExt.ext
      · simp [mixed]
      · rw [mixed_mul]
        simp [mixed,hy]

def coordinates : Coordinates W := by
  letI := Module.Finite.equiv split.symm
  exact Coordinates.choose augmentation

abbrev chart := coordinates.chart augmentation
abbrev read := coordinates.points augmentation

def includeAxes : stage (ℝ × ℝ) ⟶ chart :=
  coordinates.pull augmentation (presentation _) (squareZero _) forget

theorem restrict_axes (x : chart ⟶ line) :
    value (ℝ × ℝ) (includeAxes ≫ x) = forget (read x) :=
  Coordinates.points_pull _ _ _ _ _ _

/-- Formal restriction along any linear combination of the two axes. -/
theorem restrict_direction (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (x : chart ⟶ line) :
    value ℝ ((change L ≫ includeAxes) ≫ x) =
      TrivSqZeroExt.map L (forget (read x)) := by
  rw [Category.assoc, value_change, restrict_axes]

theorem restrictions (x y : chart ⟶ line) :
    (change (LinearMap.fst ℝ ℝ ℝ) ≫ includeAxes ≫ x =
      change (LinearMap.fst ℝ ℝ ℝ) ≫ includeAxes ≫ y ∧
     change (LinearMap.snd ℝ ℝ ℝ) ≫ includeAxes ≫ x =
      change (LinearMap.snd ℝ ℝ ℝ) ≫ includeAxes ≫ y) ↔
      includeAxes ≫ x = includeAxes ≫ y := by
  constructor
  · rintro ⟨l,r⟩
    apply (value (ℝ × ℝ)).injective
    apply axes_pullback.injective
    apply Subtype.ext
    apply Prod.ext
    · exact (value_change _ _).symm.trans ((congrArg (value ℝ) l).trans (value_change _ _))
    · exact (value_change _ _).symm.trans ((congrArg (value ℝ) r).trans (value_change _ _))
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩

theorem extensions (a : stage (ℝ × ℝ) ⟶ line) (c : ℝ) :
    ∃! x : chart ⟶ line, includeAxes ≫ x = a ∧ (read x).snd.snd = c := by
  obtain ⟨w,⟨hw,hc⟩,hu⟩ := fiber (value _ a) c
  refine ⟨read.symm w,⟨?_,?_⟩,?_⟩
  · apply (value _).injective
    rw [restrict_axes, Equiv.apply_symm_apply, hw]
  · rw [Equiv.apply_symm_apply, hc]
  · rintro y ⟨h,e⟩
    apply read.eq_symm_apply.mpr
    exact hu _ ⟨by rw [← restrict_axes,h],e⟩

/-- Restriction commutes with every smooth operation, including constants. -/
theorem smooth {n : ℕ} (g : Operation n) (x : Fin n → W) :
    forget (augmentation.eval x g) = (squareZero (ℝ × ℝ)).eval (forget ∘ x) g :=
  DFunLike.congr_fun (augmentation.natural (squareZero _) forget x).symm g

end Orbifolds.MixedProbe

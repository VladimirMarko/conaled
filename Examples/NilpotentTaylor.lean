import Applications.AD.CubicStage

/-! Recovering the square-zero, quadratic and cubic smooth stages. -/
noncomputable section
namespace Examples.NilpotentTaylor
open Applications.AD SquareKit.SmoothAlgebra Nilpotent
variable {n : ℕ}

def squareZero (V : Type*) [AddCommGroup V] [Module ℝ V]
    [Module ℝᵐᵒᵖ V] [IsCentralScalar ℝ V] : Augmentation (TrivSqZeroExt ℝ V) where
  residue := TrivSqZeroExt.fstHom ℝ ℝ V
  order := 1
  nilpotent := by
    rw [pow_two, ← le_bot_iff, Ideal.mul_le]
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx, hy]

theorem squareZero_act {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℝᵐᵒᵖ V] [IsCentralScalar ℝ V] (f : Operation n) (z : Fin n → TrivSqZeroExt ℝ V) :
    (squareZero V).eval z f = SmoothSquareZero.act f z := (squareZero V).agrees z f

theorem dual_act (f : Operation n) (z : Fin n → DualNumber ℝ) :
    (squareZero ℝ).eval z f = SmoothDual.act f z :=
  ((squareZero ℝ).agrees z f).trans (SmoothAlgebras.dual_act f z)

open SecondStage

private theorem span_cube {R : Type*} [CommRing R] (e : R) (he : e^3 = 0) :
    Ideal.span {e} ^ (2+1) ≤ (⊥ : Ideal R) := by
  rw [Ideal.span_singleton_pow, show 2+1 = 3 by rfl, he, Ideal.span_singleton_zero]

def quadratic : Augmentation stageAlgebra where
  residue := (squareZero ℝ).residue.comp project
  order := 2
  nilpotent := by
    have h : RingHom.ker ((squareZero ℝ).residue.comp project) ≤
        Ideal.span {epsilon} := by
      intro z hz
      change (coeff z).1 = 0 at hz
      rw [normal_form z, hz, map_zero, zero_add]
      apply Ideal.add_mem _ <;> apply Ideal.mul_mem_left
      · exact Ideal.subset_span (Set.mem_singleton _)
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton _)) _ (by decide)
    apply le_bot_iff.mp
    refine (Ideal.pow_right_mono h _).trans ?_
    exact span_cube epsilon epsilon_cube

theorem quadratic_act (f : Operation n) (z : Fin n → stageAlgebra) :
    quadratic.eval z f = SmoothSecondStage.act f z := quadratic.agrees z f

theorem project_act (f : Operation n) (z : Fin n → stageAlgebra) :
    project (quadratic.eval z f) = (squareZero ℝ).eval (project ∘ z) f :=
  DFunLike.congr_fun (quadratic.natural (squareZero ℝ) project z).symm f

theorem reparam_act (a b : ℝ) (f : Operation n) (z : Fin n → stageAlgebra) :
    reparam a b (quadratic.eval z f) = quadratic.eval (reparam a b ∘ z) f :=
  DFunLike.congr_fun (quadratic.natural quadratic (reparam a b) z).symm f

theorem truncate_act (f : Operation n) (z : Fin n → CubicStage.Stage) :
    CubicStage.truncate (CubicStage.augmentation.eval z f) =
      SmoothSecondStage.act f (CubicStage.truncate ∘ z) :=
  (DFunLike.congr_fun (CubicStage.augmentation.natural quadratic CubicStage.truncate z).symm
    (show freeAlgebra n from f)).trans (quadratic_act _ _)

theorem cubic_reparam_act (a b c : ℝ) (f : Operation n) (z : Fin n → CubicStage.Stage) :
    CubicStage.reparam a b c (CubicStage.augmentation.eval z f) =
      CubicStage.augmentation.eval (CubicStage.reparam a b c ∘ z) f :=
  DFunLike.congr_fun (CubicStage.augmentation.natural CubicStage.augmentation
    (CubicStage.reparam a b c) z).symm f

/-- The quadratic coefficient uses half the Hessian on the linear direction. -/
theorem hessian (f : Operation n) (x v w : Fin n → ℝ) :
    (coeff (quadratic.eval (fun i => ofCoeff (x i) (v i) (w i)) f)).2.2 =
      fderiv ℝ f.val x w + (1/2 : ℝ) * SecondOrder.second f.val x v v := by
  rw [quadratic_act]
  exact SmoothSecondStage.quadratic_coefficient f x v w

/-- Different input directions of orders one and two interact in order three. -/
theorem mixed :
    CubicStage.augmentation.eval ![CubicStage.ε, CubicStage.ε^2] multiplication =
      CubicStage.ε^3 := by
  exact (CubicStage.augmentation.smooth.multiplication ![CubicStage.ε, CubicStage.ε^2]).trans
    (pow_succ' CubicStage.ε 2).symm

example : CubicStage.augmentation.eval ![CubicStage.ε, CubicStage.ε^2] multiplication ≠ 0 :=
  by rw [mixed]; exact CubicStage.cubic_ne

/-- The missing quadratic term is real for a finite displacement. -/
theorem finite_square (x d : ℝ) : (x+d)^2 - (x^2 + 2*x*d) = d^2 := by ring

theorem dual_square (x d : ℝ) :
    (squareZero ℝ).eval ![(⟨x,d⟩ : DualNumber ℝ)]
      (substitute multiplication ![projection 0, projection 0]) =
        (⟨x^2,2*x*d⟩ : DualNumber ℝ) := by
  change (squareZero ℝ).eval ![(⟨x,d⟩ : DualNumber ℝ)] (generator 0 * generator 0) = _
  rw [map_mul, Augmentation.eval_generator]
  apply TrivSqZeroExt.ext
  · exact (pow_two x).symm
  · change x*d+d*x = 2*x*d
    ring

end Examples.NilpotentTaylor

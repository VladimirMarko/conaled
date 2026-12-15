import Applications.AD.DualTower

/-! Repeated use of one coordinate through a nonlinear composite. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.DualTower
open Applications.AD.DualTower SquareKit.SmoothAlgebra
open Applications.AD.MixedEvaluation

attribute [local instance] Stage.ring Stage.scalar Stage.smooth

variable {m : ℕ}

example (f : Operation m) (x : Fin m → ℝ) :
    top (run 0 f (seed x 0 Fin.elim0)) = f.val x := rfl

example (f : Operation m) (x v : Fin m → ℝ) :
    top (run 1 f (seed x 1 ![v])) = fderiv ℝ f.val x v :=
  (linear_coordinates _ _).symm

example (f : Operation m) (x u v w : Fin m → ℝ) :
    top (run 2 f (pack x u v w)) =
      Applications.AD.SecondOrder.second f.val x u v + fderiv ℝ f.val x w := by
  rw [← mixed_coefficient,evaluation]
  rfl

def cube : Operation 1 :=
  substitute multiplication ![substitute multiplication (fun _ => projection 0),projection 0]

private theorem cube_run {n : ℕ} (z : Fin 1 → Cube n) :
    run n cube z = z 0 * z 0 * z 0 := by
  unfold cube run
  rw [Structure.substitute,Structure.multiplication]
  change act (substitute multiplication _) z * act (projection 0) z = _
  rw [Structure.substitute,Structure.multiplication,Structure.projection]

def ones : Fin 3 → Fin 1 → ℝ := fun _ _ => 1
def input : Fin 1 → ℝ := fun _ => 1

/-- At one, the contributions to the third derivative of x⁹ are
162 from three singletons, 324 from the three pairs with singletons,
and 18 from the single triple. -/
theorem ninth : top (run 3 cube (fun _ => run 3 cube (seed input 3 ones))) = 504 := by
  rw [cube_run,cube_run]
  let z : DualNumber (DualNumber (DualNumber ℝ)) := seed input 3 ones 0
  change ((z*z*z)*(z*z*z)*(z*z*z)).snd.snd.snd = 504
  have hz : z = ⟨⟨⟨1,1⟩,⟨1,0⟩⟩,⟨⟨1,0⟩,⟨0,0⟩⟩⟩ := rfl
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_mul,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add]
  rw [hz]
  norm_num [TrivSqZeroExt.fst,TrivSqZeroExt.snd]

theorem byBlocks :
    (∑ c : OrderedFinpartition 3,
        top (run c.length cube (seed (fun _ => cube.val input) c.length
          (fun j _ => top (run (c.partSize j) cube
            (seed input (c.partSize j) (ones ∘ c.emb j))))))) = 504 :=
  (block_runs cube (fun _ => cube) input ones).symm.trans ninth

/-- A genuine third-order input survives the cube through the first
derivative. Every proper face loses that contribution. -/
def extra : Cube 3 := join (join (join 1 0) (join 0 0)) (join (join 0 0) (join 0 2))

example : top (run 3 cube (fun _ => extra)) = 6 := by
  rw [cube_run]
  let z : DualNumber (DualNumber (DualNumber ℝ)) := extra
  change (z*z*z).snd.snd.snd = 6
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_mul,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add]
  have hz : z = ⟨⟨⟨1,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,2⟩⟩⟩ := rfl
  rw [hz]
  norm_num [TrivSqZeroExt.fst,TrivSqZeroExt.snd]

example (s : Fin 3 → Bool) (h : ¬ (fun _ => true) ≤ s) :
    top (run 3 cube (fun _ => face 3 s extra)) = 0 := by
  rw [← face_run s cube (fun _ => extra),top,read_face]
  simp [h]

end Examples.DualTower

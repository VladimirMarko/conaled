import SquareKit.SmoothTaylor

/-! Finite Taylor evaluation at a nilpotent displacement. -/
noncomputable section
namespace SquareKit.SmoothAlgebra.Nilpotent
open Finset
variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
variable {n : ℕ}

/-- Ordinary algebra maps into a nilpotent thickening agree on every smooth
function once they agree on coordinates. -/
theorem ext (I : Ideal A) {r : ℕ} (hr : I ^ (r+1) = ⊥)
    (x : Fin n → ℝ) (φ ψ : freeAlgebra n →ₐ[ℝ] A)
    (he : ∀ i, φ (generator i) = ψ (generator i))
    (hx : ∀ i, φ (generator i) - algebraMap ℝ A (x i) ∈ I) : φ = ψ := by
  have h : ∀ k (f : freeAlgebra n), φ f - ψ f ∈ I ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f
      let y := fun i => algebraMap ℝ (freeAlgebra n) (x i)
      have hf := act_difference (show Operation n from f) generator y
      change f - algebraMap ℝ (freeAlgebra n) (f.val x) =
        ∑ i, (generator i - y i) * evaluate (Fin.append generator y) (differenceCoefficient f i) at hf
      have a := congrArg φ hf
      have b := congrArg ψ hf
      simp only [map_sub, map_sum, map_mul, y, AlgHom.commutes, ← he] at a b
      rw [← sub_sub_sub_cancel_right (φ f) (ψ f) (algebraMap ℝ A (f.val x)), a, b,
        ← sum_sub_distrib, pow_succ']
      apply (I * I ^ k).sum_mem
      intro i _
      rw [← mul_sub]
      exact Ideal.mul_mem_mul (hx i) (ih _)
  apply AlgHom.ext
  intro f
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (hr ▸ h (r+1) f))

variable (x : Fin n → ℝ) (v : Fin n → A)

private def partialD (f : freeAlgebra n) (i : Fin n) : freeAlgebra n := derivative f i

private theorem partialD_add (f g : freeAlgebra n) (i : Fin n) :
    partialD (f+g) i = partialD f i + partialD g i := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (f.val + g.val) z _ = _
  rw [fderiv_add ((show Operation n from f).property.differentiable (by simp) z)
    ((show Operation n from g).property.differentiable (by simp) z)]
  rfl

private theorem partialD_mul (f g : freeAlgebra n) (i : Fin n) :
    partialD (f*g) i = partialD f i * g + f * partialD g i := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (f.val * g.val) z _ = _
  rw [fderiv_mul ((show Operation n from f).property.differentiable (by simp) z)
    ((show Operation n from g).property.differentiable (by simp) z)]
  change _ = fderiv ℝ f.val z (Pi.single i 1) * g.val z + f.val z * fderiv ℝ g.val z (Pi.single i 1)
  simp [mul_comm, add_comm]

/-- Ordered coordinate derivatives, divided by the order factorial by
successive division. The order-k coefficient contains k displacement factors. -/
def coefficient : ℕ → freeAlgebra n → A
  | 0, f => algebraMap ℝ A (f.val x)
  | k+1, f => algebraMap ℝ A ((k+1 : ℝ)⁻¹) * ∑ i, v i * coefficient k (partialD f i)

theorem coefficient_add (k : ℕ) (f g : freeAlgebra n) :
    coefficient x v k (f+g) = coefficient x v k f + coefficient x v k g := by
  induction k generalizing f g with
  | zero => exact map_add (algebraMap ℝ A) _ _
  | succ k ih => simp only [coefficient, partialD_add, ih, mul_add, sum_add_distrib]

private theorem weighted (k : ℕ) (f : freeAlgebra n) :
    ((k+1 : ℕ) : A) * coefficient x v (k+1) f =
      ∑ i, v i * coefficient x v k (partialD f i) := by
  rw [coefficient, ← mul_assoc, ← map_natCast (algebraMap ℝ A), ← map_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity), map_one, one_mul]

omit [Algebra ℝ A] in
private theorem split_weight (k : ℕ) (a b : ℕ → A) :
    ((k+1 : ℕ) : A) * (∑ j ∈ range (k+2), a j * b (k+1-j)) =
      ∑ j ∈ range (k+1), (((j+1 : ℕ) : A) * a (j+1) * b (k-j) +
        a j * (((k-j+1 : ℕ) : A) * b (k-j+1))) := by
  rw [mul_sum, sum_add_distrib]
  calc
    _ = (∑ j ∈ range (k+2), (j : A) * a j * b (k+1-j)) +
        ∑ j ∈ range (k+2), a j * (((k+1-j : ℕ) : A) * b (k+1-j)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
      ring
    _ = _ := by
      rw [sum_range_succ', sum_range_succ (fun j => a j * _)]
      simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [show k + 1 - j = k - j + 1 by have := mem_range.mp hj; omega]

theorem coefficient_mul (k : ℕ) (f g : freeAlgebra n) :
    coefficient x v k (f*g) =
      ∑ j ∈ range (k+1), coefficient x v j f * coefficient x v (k-j) g := by
  induction k generalizing f g with
  | zero =>
    rw [Nat.zero_add, sum_range_one]
    exact map_mul (algebraMap ℝ A) _ _
  | succ k ih =>
    have hu : IsUnit ((k+1 : ℕ) : A) := by
      rw [← map_natCast (algebraMap ℝ A)]
      exact (isUnit_iff_ne_zero.mpr (by positivity)).map _
    apply hu.mul_left_cancel
    rw [weighted, split_weight k (fun i => coefficient x v i f) (fun i => coefficient x v i g)]
    simp only [partialD_mul, coefficient_add, ih, ← sum_add_distrib, mul_sum, weighted, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring

theorem coefficient_mem (I : Ideal A) (hv : ∀ i, v i ∈ I) (k : ℕ) (f : freeAlgebra n) :
    coefficient x v k f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [coefficient, pow_succ']
    exact (I * I ^ k).mul_mem_left _ ((I * I ^ k).sum_mem fun i _ =>
      Ideal.mul_mem_mul (hv i) (ih _))

def taylor (r : ℕ) (f : freeAlgebra n) : A :=
  ∑ k ∈ range (r+1), coefficient x v k f

variable {I : Ideal A} {r : ℕ}

theorem taylor_mul (hv : ∀ i, v i ∈ I) (hr : I ^ (r+1) = ⊥) (f g : freeAlgebra n) :
    taylor x v r (f*g) = taylor x v r f * taylor x v r g := by
  simp only [taylor, coefficient_mul, sum_mul, mul_sum]
  let s := (range (r+1)) ×ˢ (range (r+1))
  let F := fun p : ℕ × ℕ => coefficient x v p.1 f * coefficient x v p.2 g
  calc
    _ = ∑ p ∈ s.filter (fun p => p.1 + p.2 ≤ r), F p := by
      rw [sum_sigma']
      refine sum_bij' (fun p _ => (p.2, p.1-p.2)) (fun p _ => ⟨p.1+p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s, mem_sigma, mem_range, mem_filter, mem_product] at *
        omega
      · intro p hp
        simp only [s, mem_sigma, mem_range, mem_filter, mem_product] at *
        omega
      · intro p hp
        simp only [mem_sigma, mem_range] at hp
        simp [Nat.add_sub_of_le (Nat.le_of_lt_succ hp.2)]
      · intro p _
        simp
      · intros; rfl
    _ = ∑ p ∈ s, F p := by
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      have hh : r+1 ≤ p.1+p.2 := Nat.lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp,h⟩)
      have h := Ideal.mul_mem_mul (coefficient_mem x v I hv p.1 f) (coefficient_mem x v I hv p.2 g)
      rw [← pow_add] at h
      exact Ideal.mem_bot.mp (hr ▸ (Ideal.pow_le_pow_right hh h : F p ∈ I ^ (r+1)))
    _ = _ := (sum_product _ _ _).trans sum_comm

private theorem coefficient_scalar (k : ℕ) (a : ℝ) :
    coefficient x v (k+1) (algebraMap ℝ (freeAlgebra n) a) = 0 := by
  have hd (i : Fin n) : partialD (algebraMap ℝ (freeAlgebra n) a) i =
      algebraMap ℝ (freeAlgebra n) 0 := derivative_constant n a i
  induction k generalizing a with
  | zero =>
    rw [coefficient]
    simp only [hd, coefficient]
    change _ * ∑ i, v i * algebraMap ℝ A 0 = _
    simp
  | succ k ih =>
    rw [coefficient]
    simp only [hd, ih 0 (derivative_constant n 0), mul_zero, sum_const_zero]

theorem taylor_scalar (r : ℕ) (a : ℝ) :
    taylor x v r (algebraMap ℝ (freeAlgebra n) a) = algebraMap ℝ A a := by
  rw [taylor, sum_range_succ']
  simp only [coefficient_scalar, sum_const_zero, zero_add]
  rfl

def evaluation (hv : ∀ i, v i ∈ I) (hr : I ^ (r+1) = ⊥) : freeAlgebra n →ₐ[ℝ] A where
  toFun := taylor x v r
  map_zero' := by simpa using taylor_scalar x v r 0
  map_one' := by simpa using taylor_scalar x v r 1
  map_add' f g := by simp only [taylor, coefficient_add, sum_add_distrib]
  map_mul' := taylor_mul x v hv hr
  commutes' := taylor_scalar x v r

theorem evaluation_generator (hv : ∀ i, v i ∈ I) (hr : I ^ (r+1) = ⊥) (i : Fin n) :
    evaluation x v hv hr (generator i) = algebraMap ℝ A (x i) + v i := by
  have hd (j : Fin n) : partialD (generator i) j =
      algebraMap ℝ (freeAlgebra n) (if j = i then 1 else 0) := derivative_projection i j
  change taylor x v r _ = _
  rw [taylor, sum_range_succ', add_comm]
  congr 1
  cases r with
  | zero =>
    have h := hv i
    rw [pow_one] at hr
    simpa using (Ideal.mem_bot.mp (hr ▸ h : v i ∈ (⊥ : Ideal A))).symm
  | succ r =>
    rw [sum_range_succ']
    have high (k : ℕ) : coefficient x v (k+1+1) (generator i) = 0 := by
      rw [coefficient]
      simp only [hd, coefficient_scalar, mul_zero, sum_const_zero]
    simp only [high, sum_const_zero, zero_add]
    rw [coefficient]
    simp only [hd, coefficient]
    change _ * ∑ j, v j * algebraMap ℝ A (if j = i then 1 else 0) = _
    simp [apply_ite]

/-- No finite basis is needed. Only the residue and a common nilpotence
bound on its kernel enter the construction. -/
structure Augmentation (A : Type*) [CommRing A] [Algebra ℝ A] where
  residue : A →ₐ[ℝ] ℝ
  order : ℕ
  nilpotent : RingHom.ker residue ^ (order+1) = ⊥

namespace Augmentation
variable (a : Augmentation A) (b : Augmentation B)

theorem displacement (z : A) :
    z - algebraMap ℝ A (a.residue z) ∈ RingHom.ker a.residue := by
  simp [RingHom.mem_ker]

def eval (z : Fin n → A) : freeAlgebra n →ₐ[ℝ] A :=
  evaluation (a.residue ∘ z) (fun i => z i - algebraMap ℝ A (a.residue (z i)))
    (fun i => a.displacement (z i)) a.nilpotent

@[simp] theorem eval_generator (z : Fin n → A) (i : Fin n) :
    a.eval z (generator i) = z i := by
  rw [eval, evaluation_generator, Function.comp_apply, add_sub_cancel]

theorem unique (z : Fin n → A) (φ : freeAlgebra n →ₐ[ℝ] A)
    (h : ∀ i, φ (generator i) = z i) : a.eval z = φ :=
  Nilpotent.ext _ a.nilpotent (a.residue ∘ z) _ _
    (fun i => (a.eval_generator z i).trans (h i).symm)
    (fun i => by rw [a.eval_generator]; exact a.displacement _)

theorem independent (a' : Augmentation A) (z : Fin n → A) : a.eval z = a'.eval z :=
  a.unique _ _ (a'.eval_generator z)

theorem natural (φ : A →ₐ[ℝ] B) (z : Fin n → A) :
    b.eval (φ ∘ z) = φ.comp (a.eval z) :=
  b.unique _ _ fun i => by simp

theorem residue_natural (φ : A →ₐ[ℝ] B) (z : A) : b.residue (φ z) = a.residue z := by
  have h := Ideal.pow_mem_pow (a.displacement z) (a.order+1)
  rw [a.nilpotent, Ideal.mem_bot] at h
  have he := congrArg (b.residue.comp φ) h
  simp only [map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
    map_zero, AlgHom.comp_apply] at he
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)

@[instance_reducible] def smooth : Structure A where
  act f z := a.eval z f
  projection i z := a.eval_generator z i
  substitute f g z := by
    have h := a.unique (fun i => a.eval z (g i)) ((a.eval z).comp (pullback g).toAlgHom)
      (fun i => rfl)
    exact (DFunLike.congr_fun h (show freeAlgebra _ from f)).symm
  constant n c z := (a.eval z).commutes c
  addition z := by
    change a.eval z (generator 0 + generator 1) = _
    rw [map_add, eval_generator, eval_generator]
  multiplication z := by
    change a.eval z (generator 0 * generator 1) = _
    rw [map_mul, eval_generator, eval_generator]

theorem agrees [Structure A] (z : Fin n → A) (f : Operation n) :
    a.eval z f = act f z :=
  DFunLike.congr_fun (a.unique z (evaluate z).toAlgHom (evaluate_generator z)) f

/-- Any compatible smooth algebra structure coincides with Taylor evaluation. -/
theorem smooth_unique (a : Augmentation A) (s : Structure A) : a.smooth = s := by
  cases s with
  | mk op hp hs hc ha hm =>
    let _ : Structure A := ⟨op, hp, hs, hc, ha, hm⟩
    have h : (@fun {n} (f : Operation n) (z : Fin n → A) => a.eval z f) = @op := by
      funext n f z
      exact a.agrees z f
    unfold smooth
    congr 1

/-- Every algebra map preserves smooth operations, with no compatibility
hypothesis on the two choices of nilpotence bound or residue. -/
def lift (a : Augmentation A) (b : Augmentation B) [Structure A] [Structure B] (φ : A →ₐ[ℝ] B) : Hom A B where
  toFun := φ
  map_act f z := by
    rw [← a.agrees, ← b.agrees]
    exact DFunLike.congr_fun (a.natural b φ z).symm (show freeAlgebra _ from f)

end Augmentation
end SquareKit.SmoothAlgebra.Nilpotent

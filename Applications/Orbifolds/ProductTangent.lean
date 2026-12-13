import Applications.AD.SmoothAlgebras

/-! Tangents at zero of products of real lines, computed on square-zero probes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace Orbifolds.ProductTangent

open Applications.AD

variable {ι κ : Type*} {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Evaluation at the reduced point of a square-zero probe, in every coordinate. -/
def augmentation (ι V : Type*) [AddCommGroup V] [Module ℝ V] :
    (ι → TrivSqZeroExt ℝ V) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := (x i).fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The zero fiber of evaluation. Use ℝ for the dual numbers and ℝ × ℝ for two axes. -/
abbrev Fiber (ι V : Type*) [AddCommGroup V] [Module ℝ V] :=
  LinearMap.ker (augmentation ι V)

/-- Taking the nilpotent coefficients recovers the whole fiber, even for an infinite product. -/
def coordinates (ι V : Type*) [AddCommGroup V] [Module ℝ V] : Fiber ι V ≃ₗ[ℝ] (ι → V) where
  toFun x i := (x.val i).snd
  invFun v := ⟨fun i => TrivSqZeroExt.inr (v i), rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact TrivSqZeroExt.ext (congrFun x.property i).symm rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Probe
variable [Module ℝᵐᵒᵖ V] [IsCentralScalar ℝ V] [Module ℝᵐᵒᵖ W] [IsCentralScalar ℝ W]

/-- Restrict along a square-zero probe map, using its smooth algebra homomorphism. -/
def restrict (L : V →ₗ[ℝ] W) (x : Fiber ι V) : Fiber ι W :=
  ⟨fun i => SmoothAlgebras.linear L (x.val i), by
    funext i
    exact (TrivSqZeroExt.fst_map L _).trans (congrFun x.property i)⟩

theorem coordinates_restrict (L : V →ₗ[ℝ] W) (x : Fiber ι V) (i : ι) :
    coordinates ι W (restrict L x) i = L (coordinates ι V x i) :=
  TrivSqZeroExt.snd_map L _

end Probe

/-- The two axis restrictions determine a two-direction point uniquely. -/
def axes (ι : Type*) : Fiber ι (ℝ × ℝ) ≃ Fiber ι ℝ × Fiber ι ℝ where
  toFun x := (restrict (LinearMap.fst ℝ ℝ ℝ) x, restrict (LinearMap.snd ℝ ℝ ℝ) x)
  invFun p := (coordinates ι (ℝ × ℝ)).symm fun i =>
    (coordinates ι ℝ p.1 i, coordinates ι ℝ p.2 i)
  left_inv x := by
    apply (coordinates ι (ℝ × ℝ)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp only [coordinates_restrict, LinearMap.fst_apply, LinearMap.snd_apply]
  right_inv p := by
    apply Prod.ext <;> apply (coordinates ι ℝ).injective <;> funext i <;>
      simp only [coordinates_restrict, LinearEquiv.apply_symm_apply, LinearMap.fst_apply,
        LinearMap.snd_apply]

/-- Pullback along the diagonal sends both square-zero generators to ε. -/
theorem restrict_diagonal (x : Fiber ι (ℝ × ℝ)) :
    restrict (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) x =
      (axes ι x).1 + (axes ι x).2 := by
  apply (coordinates ι ℝ).injective
  funext i
  simp only [map_add, axes, Equiv.coe_fn_mk, Pi.add_apply, coordinates_restrict,
    LinearMap.add_apply]

theorem restrict_scale (c : ℝ) (x : Fiber ι ℝ) :
    restrict (c • LinearMap.id) x = c • x := by
  apply (coordinates ι ℝ).injective
  funext i
  rw [coordinates_restrict, map_smul]
  rfl

/-- The supported coordinate vectors of the tangent space, without a finite-support
restriction on the ambient product. -/
theorem independent [DecidableEq ι] :
    LinearIndependent ℝ fun i : ι => (coordinates ι ℝ).symm (Pi.single i 1) :=
  (Pi.linearIndependent_single_one ι ℝ).map' (coordinates ι ℝ).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (coordinates ι ℝ).symm.injective)

/-- Even a linear injection into a finite-dimensional real tangent space is impossible. -/
theorem not_injective [Infinite ι] [FiniteDimensional ℝ V] (f : Fiber ι ℝ →ₗ[ℝ] V) :
    ¬Function.Injective f := by
  classical
  intro hf
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
    (independent.map' f (LinearMap.ker_eq_bot.mpr hf))

section Comparison

variable (f : Fiber ι ℝ → Fiber κ ℝ)
    (g : Fiber ι (ℝ × ℝ) → Fiber κ (ℝ × ℝ))
    (ha : ∀ x, axes κ (g x) = Prod.map f f (axes ι x))
    (hd : ∀ x, restrict (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) (g x) =
      f (restrict (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) x))
    (hs : ∀ (c : ℝ) x, restrict (c • LinearMap.id) (f x) =
      f (restrict (c • LinearMap.id) x))

/-- A comparison between zero fibers that respects axes, diagonal and scalings is linear.
No linear structure on the comparison at the two-direction probe is required. -/
def linearOfNatural : Fiber ι ℝ →ₗ[ℝ] Fiber κ ℝ where
  toFun := f
  map_add' x y := by
    have h := (hd ((axes ι).symm (x, y))).symm
    rw [restrict_diagonal, restrict_diagonal, ha, Equiv.apply_symm_apply] at h
    exact h
  map_smul' c x := by
    simpa only [restrict_scale, RingHom.id_apply] using (hs c x).symm

include ha hd hs in
/-- A natural comparison to finite chart coordinates fails to be injective on dual numbers. -/
theorem no_finite_chart [Infinite ι] [Finite κ] : ¬Function.Injective f := by
  let _ := Module.Finite.equiv (coordinates κ ℝ).symm
  exact not_injective (linearOfNatural f g ha hd hs)

end Comparison

/-- Changing the factors of a product commutes with restriction on square-zero points. -/
def reindex (e : κ → ι) (x : Fiber ι V) : Fiber κ V :=
  ⟨x.val ∘ e, funext fun j => congrFun x.property (e j)⟩

/-- Any finite sample of coordinates misses some tangent direction. -/
theorem finite_sample {n : ℕ} (e : Fin n → ℕ) :
    ¬Function.Injective (reindex (V := ℝ) e) :=
  no_finite_chart (reindex e) (reindex e) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- A single point of the countable product can move in every coordinate at once. -/
example (i : ℕ) :
    ((coordinates ℕ ℝ).symm (fun _ => 1)).val i = DualNumber.eps := rfl

/-- Keeping all the coordinates allows a natural bijection, even for the countable product. -/
example : Function.Bijective
    (linearOfNatural (reindex (V := ℝ) (id : ℕ → ℕ)) (reindex id)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) :=
  Function.bijective_id

end Orbifolds.ProductTangent

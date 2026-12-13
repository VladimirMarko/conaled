import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-! Scalar extension of a pullback square. The basis argument uses coordinates
over semirings. Over rings, flatness lets us tensor a kernel instead. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.TensorPullback
open TensorProduct

section Semiring
variable {R D A B C : Type*} [CommSemiring R]
  [Semiring D] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R D] [Algebra R A] [Algebra R B] [Algebra R C]
  {u : D →ₐ[R] A} {v : D →ₐ[R] B} {f : A →ₐ[R] C} {g : B →ₐ[R] C}

/-- The map from the proposed vertex to compatible pairs. -/
def comparison (h : f.comp u = g.comp v) : D →ₐ[R] f.pullback g :=
  (u.prod v).codRestrict _ fun d => DFunLike.congr_fun h d

variable (S : Type*) [CommSemiring S] [Algebra R S]

/-- Extend a leg by the identity on the parameter algebra. -/
abbrev extend (u : D →ₐ[R] A) : S ⊗[R] D →ₐ[S] S ⊗[R] A :=
  Algebra.TensorProduct.map (AlgHom.id S S) u

theorem extend_commute (h : f.comp u = g.comp v) :
    (extend S f).comp (extend S u) = (extend S g).comp (extend S v) := by
  unfold extend
  rw [← Algebra.TensorProduct.map_id_comp, ← Algebra.TensorProduct.map_id_comp, h]

/-- The actual comparison is linear over S, so its parameter is built in. -/
abbrev tensorComparison (h : f.comp u = g.comp v) :=
  comparison (extend_commute S h)

variable {S}

theorem tensorComparison_fst (h : f.comp u = g.comp v) (x : S ⊗[R] D) :
    (tensorComparison S h x).val.1 = extend S u x := rfl

theorem tensorComparison_snd (h : f.comp u = g.comp v) (x : S ⊗[R] D) :
    (tensorComparison S h x).val.2 = extend S v x := rfl

theorem parameter (h : f.comp u = g.comp v) (s : S) :
    tensorComparison S h (s ⊗ₜ[R] (1 : D)) =
      algebraMap S ((extend S f).pullback (extend S g)) s :=
  (tensorComparison S h).commutes s

/-- Once the actual map is bijective, Mathlib derives every law of its
inverse. Both preservation proofs below use this same S-algebra map. -/
def equiv (h : f.comp u = g.comp v) (p : Function.Bijective (tensorComparison S h)) :
    S ⊗[R] D ≃ₐ[S] (extend S f).pullback (extend S g) :=
  AlgEquiv.ofBijective (tensorComparison S h) p

theorem equiv_apply (h : f.comp u = g.comp v) (p : Function.Bijective (tensorComparison S h))
    (x : S ⊗[R] D) : equiv h p x = tensorComparison S h x := rfl

theorem inverse_parameter (h : f.comp u = g.comp v)
    (p : Function.Bijective (tensorComparison S h)) (s : S) :
    (equiv h p).symm (algebraMap S ((extend S f).pullback (extend S g)) s) =
      s ⊗ₜ[R] (1 : D) :=
  (equiv h p).symm.commutes s

variable {ι : Type*} [DecidableEq ι] (b : Module.Basis ι R S)

theorem coord_extend (u : D →ₐ[R] A) (x : S ⊗[R] D) (i : ι) :
    equivFinsuppOfBasisLeft b (extend S u x) i = u (equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | add _ _ h k => simp [h, k]
  | tmul s d => simp [extend, map_smul]

/-- In coordinates the actual comparison is pointwise application of
the original comparison, including both legs. -/
theorem coord_comparison (h : f.comp u = g.comp v) (x : S ⊗[R] D) (i : ι) :
    (equivFinsuppOfBasisLeft b (tensorComparison S h x).val.1 i,
     equivFinsuppOfBasisLeft b (tensorComparison S h x).val.2 i) =
      (comparison h (equivFinsuppOfBasisLeft b x i)).val := by
  rw [tensorComparison_fst, tensorComparison_snd, coord_extend, coord_extend]
  rfl

/-- Recover the preimage at each index by applying the original comparison.
The input pair may have been lifted by either preservation proof. -/
theorem coord_inverse (h : f.comp u = g.comp v)
    (p : Function.Bijective (tensorComparison S h))
    (x : (extend S f).pullback (extend S g)) (i : ι) :
    (comparison h (equivFinsuppOfBasisLeft b ((equiv h p).symm x) i)).val =
      (equivFinsuppOfBasisLeft b x.val.1 i, equivFinsuppOfBasisLeft b x.val.2 i) := by
  rw [← coord_comparison, ← equiv_apply h p, AlgEquiv.apply_symm_apply]

theorem coord_parameter (f : A →ₐ[R] C) (g : B →ₐ[R] C) (s : S) (i : ι) :
    let p := algebraMap S ((extend S f).pullback (extend S g)) s
    (equivFinsuppOfBasisLeft b p.val.1 i, equivFinsuppOfBasisLeft b p.val.2 i) =
      (b.repr s i • (1 : A), b.repr s i • (1 : B)) := by
  exact Prod.ext (equivFinsuppOfBasisLeft_apply_tmul_apply b s 1 i)
    (equivFinsuppOfBasisLeft_apply_tmul_apply b s 1 i)

/-- A compatible pair of finitely supported families is a finitely supported
family of compatible pairs. No finite-dimensionality hypothesis enters. -/
def pairFamily (f : A →ₐ[R] C) (g : B →ₐ[R] C) (x : ι →₀ A) (y : ι →₀ B)
    (h : ∀ i, f (x i) = g (y i)) : ι →₀ (f.pullback g) :=
  Finsupp.ofSupportFinite (fun i => ⟨(x i, y i), h i⟩) (by
    apply (x.hasFiniteSupport.union y.hasFiniteSupport).subset
    intro i hi
    by_contra hn
    have hx : x i = 0 := not_ne_iff.mp fun e => hn (Or.inl e)
    have hy : y i = 0 := not_ne_iff.mp fun e => hn (Or.inr e)
    exact hi (Subtype.ext (Prod.ext hx hy)))

/-- Coordinates of a product are controlled by multiplication in the parameter
algebra. In general this is different from multiplying coefficients pointwise. -/
theorem coord_mul_tmul (s t : S) (x y : D) (i : ι) :
    equivFinsuppOfBasisLeft b ((s ⊗ₜ[R] x) * (t ⊗ₜ[R] y)) i =
      b.repr (s * t) i • (x * y) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply]

include b in
omit [DecidableEq ι] in
/-- A basis of the parameter module suffices, even with infinite index set. -/
theorem bijective_of_basis (h : f.comp u = g.comp v)
    (p : Function.Bijective (comparison h)) : Function.Bijective (tensorComparison S h) := by
  classical
  constructor
  · intro x y e
    apply (equivFinsuppOfBasisLeft b).injective
    ext i
    apply p.1
    apply Subtype.ext
    rw [← coord_comparison b h x i, ← coord_comparison b h y i, e]
  · rintro ⟨⟨x, y⟩, he⟩
    change extend S f x = extend S g y at he
    let z := pairFamily f g (equivFinsuppOfBasisLeft b x) (equivFinsuppOfBasisLeft b y)
      (fun i => by rw [← coord_extend, ← coord_extend, he])
    let e := AlgEquiv.ofBijective (comparison h) p
    let w := z.mapRange e.symm (map_zero _)
    refine ⟨(equivFinsuppOfBasisLeft b).symm w, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change extend S u _ = x
      apply (equivFinsuppOfBasisLeft b).injective
      ext i
      rw [coord_extend, LinearEquiv.apply_symm_apply]
      exact congrArg (fun t => t.val.1) (e.apply_symm_apply (z i))
    · change extend S v _ = y
      apply (equivFinsuppOfBasisLeft b).injective
      ext i
      rw [coord_extend, LinearEquiv.apply_symm_apply]
      exact congrArg (fun t => t.val.2) (e.apply_symm_apply (z i))

end Semiring

section Flat
variable {R D A B C : Type*} [CommRing R]
  [Ring D] [Ring A] [Ring B] [Ring C]
  [Algebra R D] [Algebra R A] [Algebra R B] [Algebra R C]
  {u : D →ₐ[R] A} {v : D →ₐ[R] B} {f : A →ₐ[R] C} {g : B →ₐ[R] C}
  (S : Type*) [CommRing S] [Algebra R S]

private def difference (f : A →ₐ[R] C) (g : B →ₐ[R] C) : A × B →ₗ[R] C :=
  (f.comp (AlgHom.fst R A B)).toLinearMap - (g.comp (AlgHom.snd R A B)).toLinearMap

private theorem extend_difference (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (x : S ⊗[R] (A × B)) :
    (difference f g).lTensor S x = difference (extend S f) (extend S g)
      (prodRight R R S A B x) := by
  induction x with
  | tmul s ab =>
    change s ⊗ₜ[R] (f ab.1 - g ab.2) = s ⊗ₜ[R] f ab.1 - s ⊗ₜ[R] g ab.2
    exact TensorProduct.tmul_sub _ _ _
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem extend_pair (u : D →ₐ[R] A) (v : D →ₐ[R] B) (x : S ⊗[R] D) :
    prodRight R R S A B ((u.prod v).toLinearMap.lTensor S x) =
      (extend S u x, extend S v x) := by
  induction x with
  | tmul => rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]; rfl

/-- For flat parameters, tensor the exact sequence
`0 → D → A × B → C` with last map given by subtraction. -/
theorem bijective_of_flat [Module.Flat R S] (h : f.comp u = g.comp v)
    (p : Function.Bijective (comparison h)) : Function.Bijective (tensorComparison S h) := by
  constructor
  · have hinj : Function.Injective (u.prod v).toLinearMap := fun _ _ e => p.1 (Subtype.ext e)
    intro x y e
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ hinj
    apply (prodRight R R S A B).injective
    rw [extend_pair, extend_pair]
    exact congrArg Subtype.val e
  · have hex : Function.Exact (u.prod v).toLinearMap (difference f g) := by
      intro x
      change f x.1 - g x.2 = 0 ↔ ∃ d, (u d, v d) = x
      rw [sub_eq_zero]
      constructor
      · intro hx
        obtain ⟨d, hd⟩ := p.2 ⟨x, hx⟩
        exact ⟨d, congrArg Subtype.val hd⟩
      · rintro ⟨d, rfl⟩
        exact DFunLike.congr_fun h d
    intro y
    let x := (prodRight R R S A B).symm y.val
    have hx : prodRight R R S A B x = y.val := LinearEquiv.apply_symm_apply _ _
    have hd : (difference f g).lTensor S x = 0 := by
      rw [extend_difference, hx]
      exact sub_eq_zero.mpr y.property
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact S hex x).mp hd
    exact ⟨w, Subtype.ext ((extend_pair S u v w).symm.trans ((congrArg _ hw).trans hx))⟩

end Flat
end SquareKit.TensorPullback

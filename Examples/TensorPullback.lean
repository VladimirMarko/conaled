import SquareKit.TensorPullback
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! A square gluing two pairs along their common middle coordinate. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.TensorPullback
open SquareKit.TensorPullback TensorProduct Polynomial

variable (R : Type*) [CommSemiring R]

def front : R × R × R →ₐ[R] R × R :=
  (AlgHom.fst R R _).prod ((AlgHom.fst R R R).comp (AlgHom.snd R R _))

theorem middle :
    (AlgHom.snd R R R).comp (front R) =
      (AlgHom.fst R R R).comp (AlgHom.snd R R (R × R)) := rfl

theorem glue : Function.Bijective (comparison (middle R)) := by
  constructor
  · intro x y e
    have h : ((x.1, x.2.1), x.2) = ((y.1, y.2.1), y.2) := congrArg Subtype.val e
    exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h)
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, h⟩
    change b = c at h
    subst c
    exact ⟨(a, b, d), rfl⟩

/-- Infinite basis over a semiring. -/
def polynomialGlue :=
  equiv (middle R) (bijective_of_basis (basisMonomials R) (middle R) (glue R))

example (x : R[X] ⊗[R] (R × R × R)) (i : ℕ) :
    let coords := equivFinsuppOfBasisLeft (basisMonomials R) x i
    (equivFinsuppOfBasisLeft (basisMonomials R) (polynomialGlue R x).val.1 i,
     equivFinsuppOfBasisLeft (basisMonomials R) (polynomialGlue R x).val.2 i) =
      ((coords.1, coords.2.1), coords.2.1, coords.2.2) :=
  coord_comparison (basisMonomials R) (middle R) x i

example (y : (extend R[X] (AlgHom.snd R R R)).pullback (extend R[X] (AlgHom.fst R R R)))
    (i : ℕ) :
    let c := equivFinsuppOfBasisLeft (basisMonomials R) ((polynomialGlue R).symm y) i
    ((c.1, c.2.1), c.2) = (equivFinsuppOfBasisLeft (basisMonomials R) y.val.1 i,
      equivFinsuppOfBasisLeft (basisMonomials R) y.val.2 i) :=
  coord_inverse (basisMonomials R) (middle R) _ y i

example (s : R[X]) (i : ℕ) :
    let y := polynomialGlue R (s ⊗ₜ[R] (1 : R × R × R))
    let t := s.coeff i
    (equivFinsuppOfBasisLeft (basisMonomials R) y.val.1 i,
     equivFinsuppOfBasisLeft (basisMonomials R) y.val.2 i) = ((t, t), t, t) := by
  dsimp only [polynomialGlue, equiv_apply]
  rw [parameter, coord_parameter]
  change (((s.coeff i) * 1, (s.coeff i) * 1), (s.coeff i) * 1, (s.coeff i) * 1) = _
  simp only [mul_one]

/-- Use flatness of rationalization without choosing a basis. -/
def rationalGlue :=
  letI := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  equiv (middle ℤ) (bijective_of_flat ℚ (middle ℤ) (glue ℤ))

example (s : ℚ) (a b c : ℤ) :
    (rationalGlue (s ⊗ₜ[ℤ] (a, b, c))).val =
      (s ⊗ₜ[ℤ] (a, b), s ⊗ₜ[ℤ] (b, c)) := rfl

example (s : ℚ) :
    rationalGlue.symm (algebraMap ℚ _ s) = s ⊗ₜ[ℤ] (1 : ℤ × ℤ × ℤ) :=
  inverse_parameter (middle ℤ) _ s

/-- The coefficient of degree two vanishes on X and equals one on its square.
Pointwise multiplication of the coordinate families would miss the term. -/
example :
    let t := (X : ℕ[X]) ⊗ₜ[ℕ] (1 : ℕ)
    let coords := equivFinsuppOfBasisLeft (basisMonomials ℕ) (N := ℕ)
    coords t 2 = 0 ∧ coords (t * t) 2 = 1 := by
  dsimp only
  rw [equivFinsuppOfBasisLeft_apply_tmul_apply, coord_mul_tmul]
  change (X : ℕ[X]).coeff 2 * 1 = 0 ∧ ((X : ℕ[X]) * X).coeff 2 * (1 * 1) = 1
  simp [← pow_two, coeff_X]

/-- Where both proofs apply even the inverse agrees by proof irrelevance. -/
example :
    polynomialGlue ℤ =
      equiv (middle ℤ) (bijective_of_flat ℤ[X] (middle ℤ) (glue ℤ)) := rfl

namespace ModTwo

abbrev reduce := Algebra.ofId ℤ (ZMod 2)
abbrev P := reduce.pullback reduce

/-- On a pair of equal parity, the half difference is integral. -/
def half : P →+ ℤ where
  toFun x := (x.val.2 - x.val.1) / 2
  map_zero' := rfl
  map_add' x y := by
    have hx : (2 : ℤ) ∣ x.val.2 - x.val.1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp x.property
    change (x.val.2 + y.val.2 - (x.val.1 + y.val.1)) / 2 = _
    rw [add_sub_add_comm, Int.add_ediv_of_dvd_left hx]

example : Function.Bijective (comparison (AlgHom.pullback_comm_sq reduce reduce)) :=
  Function.bijective_id

/-- Both projections lose the nonzero tensor 1 ⊗ (0, 2). -/
theorem not_injective :
    ¬Function.Injective (tensorComparison (ZMod 2) (AlgHom.pullback_comm_sq reduce reduce)) := by
  let d : P := ⟨(0, 2), by change reduce 0 = reduce 2; decide⟩
  let x := (1 : ZMod 2) ⊗ₜ[ℤ] d
  have nz : x ≠ 0 := by
    intro e
    have h := congrArg ((TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
      (half.toIntLinearMap.lTensor (ZMod 2))) e
    rw [map_zero] at h
    change (1 : ℤ) • (1 : ZMod 2) = 0 at h
    exact one_ne_zero ((one_smul ℤ (1 : ZMod 2)).symm.trans h)
  intro inj
  apply nz
  apply inj
  rw [map_zero]
  apply Subtype.ext
  change ((1 : ZMod 2) ⊗ₜ[ℤ] (0 : ℤ), (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ)) = (0, 0)
  rw [TensorProduct.tmul_zero, show (2 : ℤ) = (2 : ℤ) • (1 : ℤ) by simp,
    ← TensorProduct.smul_tmul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide,
    TensorProduct.zero_tmul]

end ModTwo
end Examples.TensorPullback

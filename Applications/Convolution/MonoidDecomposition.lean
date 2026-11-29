import Applications.Convolution.Decomposition
import Applications.Convolution.Finite

/-!
# Multiplication fibers as decomposition witnesses

The supplied antidiagonal enumerates the entire fiber, not merely the support of
two particular coefficient functions. Reassociation remembers the ordered
triple of factors. No decidable equality on the monoid is needed for this map.
-/

namespace Convolution.MonoidDecomposition

universe u v

open Finset

variable {M : Type u} [Monoid M] [HasMulAntidiagonal M]

def decomposition (M : Type u) [Monoid M] [HasMulAntidiagonal M] :
    Decomposition M where
  Witness x := ↥(mulAntidiagonal x)
  left d := d.1.1
  right d := d.1.2

/-- The enumeration carries exactly one witness for each ordered factor pair. -/
def fiberEquiv (x : M) :
    (decomposition M).Witness x ≃ {p : M × M // p.1 * p.2 = x} where
  toFun d := ⟨d.1, mem_mulAntidiagonal.mp d.2⟩
  invFun d := ⟨d.1, mem_mulAntidiagonal.mpr d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def toRight (x : M) (d : (decomposition M).LeftIterated x) :
    (decomposition M).RightIterated x :=
  ⟨⟨(d.2.1.1, d.2.1.2 * d.1.1.2), mem_mulAntidiagonal.mpr (by
      exact (mul_assoc _ _ _).symm.trans
        ((congrArg (fun y : M => y * d.1.1.2) (mem_mulAntidiagonal.mp d.2.2)).trans
          (mem_mulAntidiagonal.mp d.1.2)))⟩,
    ⟨(d.2.1.2, d.1.1.2), mem_mulAntidiagonal.mpr rfl⟩⟩

private def toLeft (x : M) (d : (decomposition M).RightIterated x) :
    (decomposition M).LeftIterated x :=
  ⟨⟨(d.1.1.1 * d.2.1.1, d.2.1.2), mem_mulAntidiagonal.mpr (by
      exact (mul_assoc _ _ _).trans
        ((congrArg (fun y : M => d.1.1.1 * y) (mem_mulAntidiagonal.mp d.2.2)).trans
          (mem_mulAntidiagonal.mp d.1.2)))⟩,
    ⟨(d.1.1.1, d.2.1.1), mem_mulAntidiagonal.mpr rfl⟩⟩

/-- Regroup `(a * b) * c` as `a * (b * c)`, retaining `a`, `b`, and `c`. -/
def reassociation : (decomposition M).Reassociation where
  equiv x :=
    { toFun := toRight x
      invFun := toLeft x
      left_inv := by
        rintro ⟨⟨⟨ab, c⟩, hc⟩, ⟨⟨a, b⟩, hab⟩⟩
        have h : a * b = ab := mem_mulAntidiagonal.mp hab
        subst ab
        rfl
      right_inv := by
        rintro ⟨⟨⟨a, bc⟩, ha⟩, ⟨⟨b, c⟩, hbc⟩⟩
        have h : b * c = bc := mem_mulAntidiagonal.mp hbc
        subst bc
        rfl }
  factors _ _ := rfl

/-- Only recognition of the identity is needed, not equality of arbitrary labels. -/
def units [DecidablePred (fun x : M => x = 1)] : (decomposition M).UnitData where
  isUnit x := x = 1
  left x := ⟨(1, x), mem_mulAntidiagonal.mpr (one_mul x)⟩
  right x := ⟨(x, 1), mem_mulAntidiagonal.mpr (mul_one x)⟩
  left_isUnit _ := rfl
  left_factor _ := rfl
  left_unique x d h := by
    change d.1.1 = 1 at h
    apply Subtype.ext
    apply Prod.ext h
    have hd := mem_mulAntidiagonal.mp d.2
    simpa only [h, one_mul] using hd
  right_isUnit _ := rfl
  right_factor _ := rfl
  right_unique x d h := by
    change d.1.2 = 1 at h
    apply Subtype.ext
    apply Prod.ext
    · have hd := mem_mulAntidiagonal.mp d.2
      simpa only [h, mul_one] using hd
    · exact h

variable {R : Type v} [Semiring R]

theorem convolution_eq (f g : M → R) (x : M) :
    (decomposition M).convolution f g x = Finite.convolution f g x :=
  Finset.sum_coe_sort (mulAntidiagonal x) (fun p => f p.1 * g p.2)

theorem unit_eq [DecidableEq M] :
    (units (M := M)).coeff (R := R) = Finite.unit := rfl

/-- Finite-support multiplication agrees when the full fibers are also finite. -/
theorem monoidAlgebra_mul (f g : MonoidAlgebra R M) (x : M) :
    (f * g).coeff x = (decomposition M).convolution f.coeff g.coeff x := by
  rw [convolution_eq, Finite.monoidAlgebra_mul]

end Convolution.MonoidDecomposition

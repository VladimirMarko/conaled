import Applications.Convolution.MonoidDecomposition

/-!
# Native word splits as decomposition witnesses

Pack the existing duplicate-free list of splits directly into a finset. This
keeps the native executable enumeration without asking for equality on letters.
The adapter selects its antidiagonal locally; it adds no competing instance.
-/

namespace Convolution.WordDecomposition

universe u v

abbrev splitAntidiagonal (α : Type u) : Finset.HasMulAntidiagonal (FreeMonoid α) where
  mulAntidiagonal w := (show Finset (List α × List α) from
    ⟨(splits w.toList : Multiset (List α × List α)), splits_nodup w.toList⟩)
  mem_mulAntidiagonal := by
    intro w p
    exact mem_splits p.1.toList p.2.toList w.toList

def decomposition (α : Type u) : Decomposition (List α) :=
  letI := splitAntidiagonal α
  MonoidDecomposition.decomposition (FreeMonoid α)

def fiberEquiv {α : Type u} (w : List α) :
    (decomposition α).Witness w ≃ {p : List α × List α // p.1 ++ p.2 = w} :=
  letI := splitAntidiagonal α
  MonoidDecomposition.fiberEquiv (M := FreeMonoid α) w

def reassociation (α : Type u) : (decomposition α).Reassociation :=
  letI := splitAntidiagonal α
  MonoidDecomposition.reassociation (M := FreeMonoid α)

def units (α : Type u) : (decomposition α).UnitData :=
  letI := splitAntidiagonal α
  letI : DecidablePred (fun w : FreeMonoid α => w = 1) := by
    intro w
    change Decidable (w.toList = [])
    cases w.toList with
    | nil => exact isTrue rfl
    | cons _ _ => exact isFalse (by intro h; cases h)
  MonoidDecomposition.units (M := FreeMonoid α)

variable {α : Type u} {R : Type v} [Semiring R]

theorem convolution_eq (f g : List α → R) (w : List α) :
    (decomposition α).convolution f g w = Convolution.convolution f g w := by
  let := splitAntidiagonal α
  calc
    (decomposition α).convolution f g w =
        Finite.convolution (fun u : FreeMonoid α => f u.toList)
          (fun u : FreeMonoid α => g u.toList) (FreeMonoid.ofList w) :=
      MonoidDecomposition.convolution_eq (M := FreeMonoid α) _ _ _
    _ = Convolution.convolution f g w := by
      rw [Convolution.convolution_splits]
      rfl

theorem unit_eq : (units α).coeff (R := R) = epsilonFn := by
  funext w
  cases w <;> rfl

/-- Compatibility with the pre-existing bundled specialization at its assumptions. -/
theorem wordEquiv_mul [DecidableEq α] (f g : Series α R) (w : List α) :
    (wordEquiv (f * g)) (FreeMonoid.ofList w) =
      (decomposition α).convolution f.coeff g.coeff w :=
  (convolution_eq _ _ _).symm

end Convolution.WordDecomposition

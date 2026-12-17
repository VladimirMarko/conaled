import Applications.Matroid.QuadrangleIntegration

/-! # Opposite products on basis quadrangles -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Quadrangles
variable {E G H : Type*} {M : _root_.Matroid E}

/-- A basis, two independent changes of labels and the fourth corner.
The missing two pairs may or may not be bases. -/
structure BasisQuadrangle (M : _root_.Matroid E) where
  B : Set E
  a : E
  b : E
  x : E
  y : E
  base : M.IsBase B
  first : Step M B a x
  second : Step M B b y
  both : Step M (replace B a x) b y

namespace BasisQuadrangle
variable (Q : BasisQuadrangle M)

abbrev A := replace Q.B Q.a Q.x
abbrev C := replace Q.B Q.b Q.y
abbrev D := replace Q.A Q.b Q.y

def Nondegenerate : Prop := Step M Q.B Q.a Q.y ∧ Step M Q.B Q.b Q.x

theorem left_ne : Q.a ≠ Q.b := by
  have := Q.both.inside
  have := Q.second.inside
  have := Q.first.outside
  simp only [mem_replace] at *
  grind

theorem right_ne : Q.x ≠ Q.y :=
  fun h ↦ Q.both.outside (by simp [h])

theorem other : Step M Q.C Q.a Q.x := by
  refine ⟨by simp [C,Q.first.inside,Q.left_ne],by simp [C,Q.first.outside,Q.right_ne],?_⟩
  rw [C,← Q.first.commute Q.second]
  exact Q.both.base

variable [CommGroup G] [CommGroup H]

/-- Product on the B,D diagonal divided by the product on A,C. -/
def ratio (q : Set E → G) := q Q.B * q Q.D / (q Q.A * q Q.C)

theorem map_ratio (f : G →* H) (q : Set E → G) :
    f (Q.ratio q) = Q.ratio (f ∘ q) := by simp [ratio]

theorem ratio_eq_one_iff (q : Set E → G) :
    Q.ratio q = 1 ↔ q Q.B * q Q.D = q Q.A * q Q.C :=
  div_eq_one

theorem balanced_iff (q : Set E → G) : Balanced M q ↔ ∀ R : BasisQuadrangle M, R.ratio q = 1 :=
  ⟨fun h R ↦ (R.ratio_eq_one_iff q).mpr (h R.base R.first R.second R.both),
    fun hq B a b x y h e f g ↦ by
      exact ((BasisQuadrangle.mk B a b x y h e f g).ratio_eq_one_iff q).mp (hq _)⟩

end BasisQuadrangle
end Applications.Matroid

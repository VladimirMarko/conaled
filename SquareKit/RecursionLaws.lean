import SquareKit.Simultaneous

/-! Equations for least selection. The parameter need not have a bottom. -/
namespace SelectedFixedPoint
open OmegaCompletePartialOrder

variable {P Q X Y : Type*} [OmegaCompletePartialOrder P] [OmegaCompletePartialOrder Q]
  [OmegaCompletePartialOrder X] [OrderBot X] [OmegaCompletePartialOrder Y] [OrderBot Y]

def substitute (f : P × X →𝒄 X) (u : Q →𝒄 P) : Q × X →𝒄 X :=
  f.comp (.ofFun (fun z => (u z.1,z.2)) (Prod.ωScottContinuous.prodMk
    (u.ωScottContinuous.comp Prod.ωScottContinuous_fst) Prod.ωScottContinuous_snd))

theorem parameter (f : P × X →𝒄 X) (u : Q →𝒄 P) :
    inner (substitute f u) = (inner f).comp u := by
  ext q
  rfl

/-- Sliding around a composite does not require a strict factor. -/
theorem slide (f : X →𝒄 Y) (g : Y →𝒄 X) :
    f (solution (g.comp f)) = solution (f.comp g) := by
  apply le_antisymm
  · have h : g (f (g (solution (f.comp g)))) = g (solution (f.comp g)) :=
      congrArg g (solution_fixed (f.comp g))
    exact (f.monotone (solution_le (g.comp f) h.le)).trans_eq (solution_fixed (f.comp g))
  · exact solution_le _ (congrArg f (solution_fixed (g.comp f))).le

def diagonalBody (f : X × X →𝒄 X) : X →𝒄 X :=
  f.comp (.ofFun (fun x => (x,x)) (Prod.ωScottContinuous.prodMk
    ωScottContinuous.id ωScottContinuous.id))

/-- Solving the inner equation at each parameter and then feeding back the
parameter selects the same answer as tying both inputs together. -/
theorem double_dagger (f : X × X →𝒄 X) :
    solution (inner f) = solution (diagonalBody f) := by
  apply le_antisymm
  · exact solution_le _ (solution_le (sectionAt f _) (solution_fixed (diagonalBody f)).le)
  · apply solution_le
    have h := inner_fixed f (solution (inner f))
    rw [solution_fixed (inner f)] at h
    exact h.le

end SelectedFixedPoint

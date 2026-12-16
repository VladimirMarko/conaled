import Run
import Selected

namespace Twice
open Explanation Auxiliary

noncomputable def left : Permit := ⟨site,auxName⟩
noncomputable def right : Permit := ⟨[.arg,.arg],auxName⟩

theorem distinct : left.site ≠ right.site := by decide +kernel

theorem paired : AtCall snap root left [right] entries :=
  at_call (by decide +kernel)

theorem reversed : AtCall snap root right [left] entries :=
  at_call (by decide +kernel)

theorem copied : atSite snap root [left,left] [] entries = false := by decide +kernel

theorem transplant_right {A : Type} [DecidableEq A] (c : Context A)
    (event : Observation A) (h : event.context.site = left.site) :
    explain { c with site := right.site } event = none := by
  apply transplant
  intro eq
  exact distinct ((congrArg Explanation.Context.site eq).trans h).symm

end Twice

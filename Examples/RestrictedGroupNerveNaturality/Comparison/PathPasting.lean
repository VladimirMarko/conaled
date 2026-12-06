import Examples.RestrictedGroupNerveRecovery

/-! Native square pasting and path units. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A a c))
    (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = Term.reindex a (projection (interval Γ)))
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = pathApp q)
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = pathApp r)
noncomputable def concatComparison : Term (homogeneousPath (homogeneousPath A a c)
    (homogeneousConcat F hF p q) r) := by
  let l := Term.reindex a (projection (interval Γ))
  let h := (pathApp_one p).trans (pathApp_zero q).symm
  let w := NativeSquare.fill F false l (pathApp q) (pathApp p) (pathApp_zero p) h
  let H := SquareOutputComparison.outputs l (pathApp q) w
    (NativeSquare.fill_left F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h)
    (NativeSquare.fill_right F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h)
    z hl hr false
    ((NativeSquare.fill_source F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h).trans hb.symm) F hF
  let j := PathMapCoherence.endpointIso
    (show Term.reindex l (endpointSub Γ true) = a from rfl) (pathApp_one q)
  let K := homogeneousPathMap j.hom H
  apply Term.map (PathMapCoherence.endpointIso (c := homogeneousConcat F hF p q) (d := r) ?_ ?_).hom K
  · apply pathApp_injective
    rfl
  · apply pathApp_injective
    exact ht
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p : Term (homogeneousPath A a b))
noncomputable def rightUnit : Term (homogeneousPath (homogeneousPath A a b)
    (homogeneousConcat F hF p (homogeneousRefl b)) p) := by
  let z := Term.reindex (pathApp p) (projection (interval (total (interval Γ))))
  apply concatComparison F hF p (homogeneousRefl b) p z
  · change Term.reindex (Term.reindex (pathApp p) (endpointSub Γ false)) (projection (interval Γ)) = _
    exact congrArg (fun t : Term A => Term.reindex t (projection (interval Γ))) (pathApp_zero p)
  · change Term.reindex (Term.reindex (pathApp p) (endpointSub Γ true)) (projection (interval Γ)) = _
    exact congrArg (fun t : Term A => Term.reindex t (projection (interval Γ))) (pathApp_one p)
  · rfl
  · rfl
noncomputable def reverseCancel : Term (homogeneousPath (homogeneousPath A b b)
    (homogeneousConcat F hF (homogeneousReverse F hF p) p) (homogeneousRefl b)) := by
  let c := Term.reindex b (projection (interval Γ))
  let z := NativeSquare.fill F true c (pathApp p) c rfl (pathApp_one p).symm
  apply concatComparison F hF (homogeneousReverse F hF p) p (homogeneousRefl b) z
  · exact NativeSquare.fill_left F hF true c (pathApp p) c rfl (pathApp_one p).symm
  · exact NativeSquare.fill_right F hF true c (pathApp p) c rfl (pathApp_one p).symm
  · rfl
  · exact NativeSquare.fill_source F hF true c (pathApp p) c rfl (pathApp_one p).symm
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

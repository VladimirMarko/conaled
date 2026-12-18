import Applications.AD.HoleSensitivity
import Applications.Containers.OpenTerm

/-! A free variable can feed several occurrence coordinates of a smooth
consumer. Differentiate after wiring, keeping a summand per address. -/
namespace Applications.AD.Occurrence
open HoleSensitivity Containers.OpenTerm SquareKit.DependentTheoryMaps
noncomputable section
variable {I V E F : Type} [Fintype I] [Fintype V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def wire (a : I → V) : (V → E) →L[ℝ] (I → E) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a i)

theorem shared (f : DMap (I → E) F) (a : I → V) (x v : V → E) :
    fderiv ℝ (fun y => f.primal (y ∘ a)) x v =
      ∑ i, fderiv ℝ (restrictAt f (x ∘ a) i).primal (x (a i)) (v (a i)) := by
  change fderiv ℝ (f.comp (DMap.linear (wire a))).primal x v = _
  rw [← DMap.derivative_eq_fderiv]
  exact (congrArg (fun L : (I → E) →L[ℝ] F => L (v ∘ a))
    (f.derivative_eq_fderiv (x ∘ a))).trans (decompose f _ _)

theorem selected {S : Signature} (t : Expr S V)
    (f : DMap (Fin (ports t).length → E) F) (x : V → E) (z : V) (u : E) [DecidableEq V] :
    fderiv ℝ (fun y => f.primal (y ∘ (ports t).get)) x (Pi.single z u) =
      ∑ i ∈ Finset.univ.filter (fun i => (ports t).get i = z),
        fderiv ℝ (restrictAt f (x ∘ (ports t).get) i).primal (x z) u := by
  rw [shared,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : (ports t).get i = z
  · rw [ite_eq_left e,e,Pi.single_eq_same]
  · rw [ite_eq_right e,Pi.single_eq_of_ne e,map_zero]

end
end Applications.AD.Occurrence

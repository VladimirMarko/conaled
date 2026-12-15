import Applications.AD.Modes
import Applications.Parallel.ShapeContainer
import Applications.Parallel.HoleCounting

/-! A one-hole context selects an input direction. A differentiable
consumer supplies its sensitivity. -/
namespace Applications.AD.HoleSensitivity
open Applications.Containers Applications.Parallel
noncomputable section
open Classical

variable {I E F V R : Type} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

def injection (i : I) : E →L[ℝ] (I → E) :=
  ContinuousLinearMap.single ℝ (fun _ => E) i

/-- The primal actually executes the container plug. -/
def insert (h : Hole I E) : DMap E (I → E) where
  primal := fill h
  derivative _ := injection h.1
  correct x := by
    have e : fill h = fun a => injection h.1 a + fill h 0 := by
      funext a i
      by_cases hi : i = h.1
      · subst i
        simp [injection]
      · simp [injection, away h _ i hi, Pi.single_eq_of_ne hi]
    rw [e]
    exact ((DMap.linear (injection (E := E) h.1)).correct x).add_const _

theorem cut (s : Shape) (c : Dissection.Cut s E E) (x : E) :
    HasFDerivAt (fun y => Holes.read s (Dissection.plug id id y s c))
      (injection (E := E) (ShapeContainer.diagonal s E c).1) x := by
  simp_rw [ShapeContainer.fill_diagonal]
  exact (insert (ShapeContainer.diagonal s E c)).correct x

def freeze (x : I → E) (i : I) : Hole I E := ⟨i,fun j => x j.1⟩

omit [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem restore (x : I → E) (i : I) : fill (freeze x i) (x i) = x := by
  funext j
  by_cases e : j = i
  · subst j; exact at_hole (freeze x i) _
  · exact away (freeze x i) _ j e

def restrictAt (f : DMap (I → E) F) (x : I → E) (i : I) : DMap E F :=
  f.comp (insert (freeze x i))

theorem weight (f : DMap (I → E) F) (x : I → E) (i : I) :
    (restrictAt f x i).derivative (x i) = (f.derivative x).comp (injection i) := by
  change (f.derivative (fill (freeze x i) (x i))).comp (injection i) = _
  rw [restore]

theorem decompose (f : DMap (I → E) F) (x v : I → E) :
    fderiv ℝ f.primal x v = ∑ i, fderiv ℝ (restrictAt f x i).primal (x i) (v i) := by
  simp_rw [← DMap.derivative_eq_fderiv, weight]
  exact (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => E) (f.derivative x) v).symm

theorem forward_sum (f : DMap (I → E) F) (x : I → E) (seed : V →L[ℝ] (I → E)) (v : V) :
    (forward f x seed).2 v = ∑ i, (forward (restrictAt f x i) (x i)
      ((ContinuousLinearMap.proj i).comp seed)).2 v := by
  simp_rw [forward_correct]
  exact decompose f x (seed v)

theorem reverse_sum (f : DMap (I → E) F) (x v : I → E) (k : F →L[ℝ] R) :
    (reverse f x).2 k v = ∑ i, (reverse (restrictAt f x i) (x i)).2 k (v i) := by
  simp_rw [reverse_correct]
  rw [decompose, map_sum]

theorem shared (f : DMap (I → E) F) (g : DMap V (I → E)) (x v : V) (k : F →L[ℝ] R) :
    (reverse (f.comp g) x).2 k v =
      ∑ i, (reverse (restrictAt f (g.primal x) i) (g.primal x i)).2 k (g.derivative x v i) := by
  rw [reverse_comp]
  exact reverse_sum f (g.primal x) (g.derivative x v) k

end
end Applications.AD.HoleSensitivity

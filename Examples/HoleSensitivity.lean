import Applications.AD.HoleSensitivity

/-! One position can have zero weight, and one value can receive two weights. -/
namespace Examples.HoleSensitivity
open Applications.AD Applications.AD.HoleSensitivity
noncomputable section

private def coord (i : Bool) : DMap (Bool → ℝ) ℝ :=
  DMap.linear (ContinuousLinearMap.proj i)

private def weighted := (coord false).add ((coord true).scale 3)

private theorem different_weights (x : ℝ) :
    (restrictAt weighted (fun _ => x) false).derivative x 1 = 1 ∧
    (restrictAt weighted (fun _ => x) true).derivative x 1 = 3 := by
  have h (i : Bool) := DFunLike.congr_fun (weight weighted (fun _ => x) i) 1
  constructor
  · exact (h false).trans (by simp [weighted,coord,DMap.add,DMap.linear,DMap.scale,injection])
  · exact (h true).trans (by simp [weighted,coord,DMap.add,DMap.linear,DMap.scale,injection])

private def multiply := (coord false).mul (coord true)

private theorem zero_weight (x : Bool → ℝ) (h : x true = 0) :
    (restrictAt multiply x false).derivative (x false) = 0 := by
  rw [weight]
  apply ContinuousLinearMap.ext
  intro v
  simp [multiply,coord,DMap.mul,DMap.linear,injection,h]

private def twice : DMap ℝ (Bool → ℝ) :=
  DMap.linear (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ))

private theorem shared_square (x v : ℝ) :
    (reverse (multiply.comp twice) x).2 (ContinuousLinearMap.id ℝ ℝ) v =
      x * v + x * v := by
  rw [shared, Fintype.sum_bool]
  simp [reverse,weight,multiply,coord,twice,DMap.mul,DMap.linear,injection]

private theorem empty (f : DMap (Empty → ℝ) ℝ) (x v : Empty → ℝ) :
    fderiv ℝ f.primal x v = 0 := by
  rw [decompose]
  simp

open Applications.Parallel
private abbrev pair := Shape.prod .leaf .leaf
private theorem shape_tangent (q x v : ℝ) :
    Holes.read pair (0,v) =
      fderiv ℝ (fun y => Holes.read pair (Dissection.plug id id y pair (.inr (q,())))) x v := by
  rw [(cut pair (.inr (q,())) x).fderiv]
  change _ = injection (I := Unit ⊕ Unit) (.inr ()) v
  funext i
  cases i <;> simp [Holes.read,injection]

end
end Examples.HoleSensitivity

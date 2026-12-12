import SquareKit.Internal.Cubical.SmoothBasedPath
import SquareKit.Internal.Cubical.SmoothLiftComparison
import SquareKit.Internal.Cubical.SmoothEquivCorrection

/-! A contraction projecting to the prescribed paths gives
an equivalence with the based path display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Based
open CategoryTheory Limits IndexedTree
universe u
variable {Z X W : Ordinary.{u}} {p : X ⟶ W} {y : W ⟶ X} (hy : y ≫ p = 𝟙 W)
    {r : Z ⟶ X} {f : Z ⟶ paths hy} {c : W ⟶ Z}
    {F : Composition p} {G : Composition r}

theorem recognize (hF : F.Lawful) (hG : G.Lawful) (hf : f ≫ display hy = r)
    (hc : c ≫ f = center hy) (H : Line Z Z) (hH : H.Above r ((path hy).reindex f))
    (s : H.atEnd false = 𝟙 Z) (t : H.atEnd true = (r ≫ p) ≫ c) :
    Nonempty (VerticalInverse r (display hy) f) := by
  have h : (base hy ≫ c) ≫ r = (path hy).atEnd true := by
    rw [finish, Category.assoc, ← hf, ← Category.assoc c, hc, center_over]
  let U := G.returnLine (path hy) _ h
  have hu : U.Above r (path hy) := G.returnLine_over hG h
  have u : U.atEnd true = base hy ≫ c := G.returnLine_start hG h
  have b : U.atEnd false ≫ r = display hy := (Line.Above.atEnd hu false).trans (start hy)
  have a : (U.reindex f).atEnd true = H.atEnd true := by
    change f ≫ U.atEnd true = _
    rw [u, t, base, ← Category.assoc, ← Category.assoc, hf]
  have v : (U.reindex f).Above r ((path hy).reindex f) := fun x i => hu (atLabel f x) i
  obtain ⟨K, k, k₀, k₁⟩ := compare_lifts hG v hH a
  obtain ⟨D, d, d₀, d₁⟩ := contraction hy
  have w : (U.post f).Above (display hy) (path hy) := by
    intro X I x j
    exact (congrArg (fun m => atLabel m (U.val x j)) hf).trans (hu x j)
  have l : (U.post f).atEnd true = D.atEnd true := by
    change U.atEnd true ≫ f = _
    rw [u, Category.assoc, hc, d₁]
  obtain ⟨J, j, j₀, j₁⟩ := compare_lifts ((family hy).lawful hF) w d l
  refine ⟨⟨hf, U.atEnd false, b, K, ?_, k₀, k₁.trans s, J, ?_, j₀, j₁.trans d₀⟩⟩
  · have z : ((path hy).reindex f).atEnd false = r :=
      (congrArg (f ≫ ·) (start hy)).trans hf
    rw [z] at k
    exact @k
  · rw [start] at j
    exact @j

end SquareKit.Cubical.SmoothModes.Based

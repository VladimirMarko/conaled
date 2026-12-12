import SquareKit.Internal.Cubical.SmoothLocalLifting
import SquareKit.Internal.Cubical.SmoothEquivCorrection

/-! Compare two local extensions of the same family. The prescribed
forward map need only commute with the two units. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.LocalLifting
open CategoryTheory Limits IndexedTree
universe u
variable {X Y Z W : Ordinary.{u}} {i : X ⟶ Y} {j : X ⟶ Z}
    {p : Y ⟶ W} {q : Z ⟶ W} {f : Y ⟶ Z}
    (I : LocalLifting i) (J : LocalLifting j)
    (R : Patching (Projection.ofMap p)) (S : Patching (Projection.ofMap q))
    {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)

include I R hF in
theorem endomorphism {m : Y ⟶ Y} (h : m ≫ p = p) (a : i ≫ m = i) :
    ∃ L : Line Y Y, L.Above p (Line.const p) ∧ L.atEnd false = m ∧
      L.atEnd true = 𝟙 Y ∧ L.reindex i = Line.const i :=
  I.line R hF h (Category.id_comp _) (Line.const i) (fun _ _ => rfl) a.symm (Category.comp_id _).symm

include I J R S hF hG in
theorem compare (a : i ≫ f = j) (b : f ≫ q = p) :
    ∃ v : VerticalInverse p q f, j ≫ v.inv = i ∧ v.left.reindex i = Line.const i ∧
      v.right.reindex j = Line.const j := by
  obtain ⟨g, r, s⟩ := J.lift R hF i q (by rw [← b, ← Category.assoc, a])
  obtain ⟨K, k, k₀, k₁, l⟩ := I.endomorphism R hF (m := f ≫ g)
    (by rw [Category.assoc, s, b]) (by rw [← Category.assoc, a, r])
  obtain ⟨L, u, u₀, u₁, t⟩ := J.endomorphism S hG (m := g ≫ f)
    (by rw [Category.assoc, b, s]) (by rw [← Category.assoc, r, a])
  exact ⟨⟨b, g, s, K, k, k₀, k₁, L, u, u₀, u₁⟩, r, l, t⟩

end SquareKit.Cubical.SmoothModes.LocalLifting

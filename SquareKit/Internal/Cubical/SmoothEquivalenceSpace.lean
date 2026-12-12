import SquareKit.Internal.Cubical.SmoothContractFiber
import SquareKit.Internal.Cubical.SmoothContractionSpace

/-! The internal witness that every fiber of a given function is contractible. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree SectionSpace
universe u
variable {W M T A : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A} {p : M ⟶ W}

namespace DisplayedFiber
variable {D : Ordinary.{u}}
def proofs (a : A ⟶ W) (q : D ⟶ A) : Ordinary.{u} :=
  (space a (𝟙 A) (ContractionSpace.projection q)).left
def isEquiv (a : A ⟶ W) (q : D ⟶ A) : proofs a q ⟶ W :=
  display a (𝟙 A) (ContractionSpace.projection q)

variable {V B N : Ordinary.{u}} {b : B ⟶ V} {i : W ⟶ V} {n : A ⟶ B}
    (j : IsPullback n a b i)

def centerAt (j : IsPullback n a b i) (q : N ⟶ B) (z : W ⟶ proofs b q)
    (u : z ≫ isEquiv b q = i) : A ⟶ N :=
  atSquare (q := ContractionSpace.projection q) (i := 𝟙 B) j.flip z u ≫ ContractionSpace.display q

theorem package {q : D ⟶ A} {d : N ⟶ B} {g : D ⟶ N} (sq : IsPullback g q d n)
    {c : A ⟶ D} (hc : c ≫ q = 𝟙 _)
    (K : Line D D) (k : K.Above q (Line.const q))
    (s : K.atEnd false = q ≫ c) (r : K.atEnd true = 𝟙 _) :
    ∃ (z : W ⟶ proofs b d) (u : z ≫ isEquiv b d = i),
      centerAt j d z u = c ≫ g := by
  obtain ⟨m, h, v, _⟩ := ContractionSpace.relative sq hc K k s r
  obtain ⟨z, w, bz⟩ := atSquare_exists j.flip (q := ContractionSpace.projection d)
    (i := 𝟙 B) m (v.trans (Category.comp_id _).symm)
  exact ⟨z, w, (congrArg (· ≫ ContractionSpace.display d) bz).trans h⟩
end DisplayedFiber

namespace VerticalInverse
open DisplayedFiber
variable (v : VerticalInverse t a e) {F : Composition a} {G : Composition t}
    (hF : F.Lawful) (hG : G.Lawful)

theorem fiber_center :
    ∃ c : A ⟶ total v.over, c ≫ source v.over = v.inv ∧ c ≫ target v.over = 𝟙 _ ∧
      (family v.over).line c = v.right :=
  realize v.over v.inv (𝟙 _) v.right (by rw [Category.id_comp]; exact v.right_over)
    v.right_start v.right_finish

include hF hG in
theorem internal :
    ∃ (z : W ⟶ proofs a (target v.over)) (u : z ≫ isEquiv a (target v.over) = 𝟙 W),
      let c := centerAt (IsPullback.of_id_fst (f := a)) (target v.over) z u
      c ≫ source v.over = v.inv ∧ c ≫ target v.over = 𝟙 _ ∧
        (family v.over).line c = v.right := by
  obtain ⟨c, l, r, u⟩ := v.fiber_center
  obtain ⟨K, k, s, t⟩ := contract v.over (v.lawful hF hG) r
  obtain ⟨z, w, bz⟩ := package (IsPullback.of_id_fst (f := a)) IsPullback.of_id_fst r K k s t
  rw [Category.comp_id] at bz
  refine ⟨z, w, ?_⟩
  simp only [bz]
  exact ⟨l, r, u⟩
end VerticalInverse
end SquareKit.Cubical.SmoothModes

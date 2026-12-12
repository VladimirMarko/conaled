import SquareKit.Internal.Cubical.SmoothModeRight

/-! Coherence of the transported choices on cartesian squares.
Freshly chosen operations need not agree. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Internal
universe u
theorem LocalOperations.ext {A W : Ordinary.{u}} {p : A ⟶ W} {P Q : LocalOperations p}
    (h : P.comp = Q.comp) (k : P.patch = Q.patch) : P = Q := by
  cases P
  cases Q
  congr 1

namespace Mode
variable {i j : Mode} {X Y Z : objects.{u} i} {S : Over X} {T : Over Y} {U : Over Z}
    {σ : X ⟶ Y} {τ : Y ⟶ Z} {m : S.left ⟶ T.left} {n : T.left ⟶ U.left}

theorem pull_id (e : IsPullback (𝟙 S.left) S.hom S.hom (𝟙 X)) (P : Admitted S) :
    pull e P = P := by
  cases i
  · exact Subtype.ext (Composition.pull_id P.property (ambient_square e))
  · exact LocalOperations.ext (Composition.pull_id P.lawful e) (P.patch.pull_id e)

theorem pull_paste (e : IsPullback m S.hom T.hom σ) (k : IsPullback n T.hom U.hom τ)
    (P : Admitted U) : pull e (pull k P) = pull (e.paste_horiz k) P := by
  cases i
  · exact Subtype.ext (Composition.pull_paste P.property (ambient_square k) (ambient_square e))
  · exact LocalOperations.ext (Composition.pull_paste P.lawful k e) (P.patch.pull_paste k e)

section
variable (p : Quiver.Path j i)
    {D : Over ((action p).inverseImage.obj X)} {E : Over ((action p).inverseImage.obj Y)}
    {G : Over ((action p).inverseImage.obj Z)}
    {a : D.left ⟶ E.left} {b : E.left ⟶ G.left}
    (e : IsPullback a D.hom E.hom ((action p).inverseImage.map σ))
    (k : IsPullback b E.hom G.hom ((action p).inverseImage.map τ))

def substitute (P : Admitted E) :=
  pull ((action p).directMap_square e) (rightOps p P)

theorem right_paste (P : Admitted G) :
    pull ((action p).directMap_square e) (substitute p k P) =
      substitute p (D := D) (E := G) (σ := σ ≫ τ) (a := a ≫ b)
        (by rw [Functor.map_comp]; exact e.paste_horiz k) P := by
  unfold substitute
  rw [pull_paste]
  have w := (action p).directMap_comp e.w k.w
  congr 1
end
end Mode
end SquareKit.Cubical.SmoothModes

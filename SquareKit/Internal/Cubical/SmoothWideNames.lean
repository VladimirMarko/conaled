import SquareKit.Internal.Cubical.SmoothWideViews
import SquareKit.Internal.Cubical.SmoothLiftTower

/-! The decoder square on each small probe, with the two universe lifts flattened. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SplitPresheaf
open RepresentableClassification
universe u v
variable {P Q : Ordinary.{u}} {A W : Ordinary.{max (u+1) v}}
    {p : A ⟶ W} (hp : SmallFibers.{max (u+1) v, u} p)
    (s : raise.{u, max (u+1) v}.obj P ⟶ W) (t : Q ⟶ P)
    {S : System.{u} (Site × Cube)} (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    (D : S.Data (flat.obj P))

def align (P : Ordinary.{u}) :=
  flatten.{u, u+1, v} (presentation.functor.obj (flat.obj P)) ≪≫
    raise.{u, max (u+1) v}.mapIso (plain P)

theorem aligned :
    IsPullback (flatten.{u, u+1, v} (total hp s)).hom
      (raise.{u+1, v}.map (raise.{u, u+1}.map (display (family hp s))))
      (raise.map (proj hp s)) (align.{u, v} P).hom :=
  IsPullback.of_horiz_isIso ⟨rfl⟩

def name := (align.{u, v} P).inv ≫ raise.{u+1, v}.map (presentation.functor.map (S.code D))
def label := (flatten.{u, u+1, v} (presentation.functor.obj (extension (underlyingAt e D)))).inv ≫
  raise.{u+1, v}.map (presentation.functor.map (classify e D))

abbrev projection (U : Ty (flat.obj P)) := display U ≫ (plain P).hom

theorem decoded :
    IsPullback (label.{u, v} e D) (raise.map (projection (underlyingAt e D)))
      (raise.map (universal e)) (name.{u, v} D) := by
  have h : IsPullback (flatten.{u, u+1, v} (presentation.functor.obj (extension (underlyingAt e D)))).inv
      (raise.map (projection (underlyingAt e D)))
      (raise.{u+1, v}.map (raise.{u, u+1}.map (display (underlyingAt e D))))
      (align.{u, v} P).inv := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact h.paste_horiz (raise_square (raised_pullback e D))

theorem name_pre :
    name.{u, v} (S := S) (S.restrict D (flat.map t)) =
      raise.map t ≫ name.{u, v} D := by
  rw [name, S.code_reindex]
  erw [Functor.map_comp, Functor.map_comp]
  rfl

theorem label_pre
    (m : extension (underlyingAt e (S.restrict D (flat.map t))) ⟶ extension (underlyingAt e D))
    (hm : ∀ I x, (m.app I x).1 = (flat.map t).app I x.1)
    (hv : ∀ I x, HEq (m.app I x).2 x.2) :
    raise.map (presentation.functor.map m) ≫ label.{u, v} e D =
      label.{u, v} e (S.restrict D (flat.map t)) := by
  unfold label
  rw [← Decoding.classify_pre e D (flat.map t) m hm hv]
  erw [Functor.map_comp, Functor.map_comp]
  rfl
end SquareKit.Cubical.SmoothModes.Mixed.Wide

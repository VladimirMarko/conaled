import SquareKit.Internal.Cubical.SmoothRaiseRestriction
import SquareKit.Internal.Cubical.SmoothRaiseChange
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! Composition and patching restrict strictly to the small representatives. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SplitPresheaf
universe u v
variable {P Q : Ordinary.{u}} {A W : Ordinary.{max u v}}
    {p : A ⟶ W} (hp : SmallFibers.{max u v, u} p) (s : raise.{u, v}.obj P ⟶ W) (t : Q ⟶ P)

theorem input :
    IsPullback (front hp s) (raise.map (display (family hp s))) p (raise.map (plain P).hom ≫ s) := by
  have e : IsPullback (𝟙 _) (raise.map (display (family hp s))) (raise.map (proj hp s))
      (raise.map (plain P).hom) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, proj, Functor.map_comp]⟩
  have d := e.paste_horiz (Wide.square hp s)
  rw [Category.id_comp] at d
  exact d

def view {F : Composition p} (hF : F.Lawful) : Filled (flat.obj P) where
  family := family hp s
  comp := (Composition.pull hF (input hp s)).lower
  lawful := Composition.lower_lawful (Composition.pull_lawful hF (input hp s))

def localView (L : LocalOperations p) : Local (flat.obj P) :=
  ⟨view hp s L.lawful, (L.patch.pull (input hp s)).lower⟩

abbrev along := presentation.functor.map (lift (family hp s) (flat.map t))

theorem front_pre :
    raise.map (along hp s t) ≫ front hp s = front hp (raise.map t ≫ s) := rfl

theorem plain_pre :
    presentation.functor.map (flat.map t) ≫ (plain P).hom = (plain Q).hom ≫ t := rfl

theorem comp_pre {F : Composition p} (hF : F.Lawful) :
    ((view hp s hF).reindex (flat.map t)).comp = (view hp (raise.map t ≫ s) hF).comp := by
  let e := Mixed.square (family hp s) (flat.map t)
  refine (Composition.lower_pull e (Composition.pull_lawful hF (input hp s))).symm.trans ?_
  exact congrArg Composition.lower (Composition.pull_paste hF (input hp s) (raise_square e))

theorem view_pre {F : Composition p} (hF : F.Lawful) :
    (view hp s hF).reindex (flat.map t) = view hp (raise.map t ≫ s) hF := by
  exact Filled.eq_of_comp (comp_pre hp s t hF)

theorem localView_pre (L : LocalOperations p) :
    (localView hp s L).reindex (flat.map t) = localView hp (raise.map t ≫ s) L := by
  apply Local.eq_of_operations
  · exact comp_pre hp s t L.lawful
  · let e := Mixed.square (family hp s) (flat.map t)
    refine (Patching.lower_pull e (L.patch.pull (input hp s))).symm.trans ?_
    exact congrArg Patching.lower (L.patch.pull_paste (input hp s) (raise_square e))
end SquareKit.Cubical.SmoothModes.Mixed.Wide

import SquareKit.Internal.Cubical.SmoothGenericBox
import SquareKit.Internal.Cubical.IntervalExtension

/-! Smooth presheaves that are constant in the cube dimension. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
open Presheaf (dropOpp specializeOpp)
universe u
abbrev Base := Siteᵒᵖ ⥤ Type u
def embed : Base.{u} ⥤ Ordinary.{u} :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const Cubeᵒᵖ)
abbrev Obj := Sheaf SmoothOpenSite.topology Type
abbrev lift (A : Obj) := embed.obj A.obj

variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B : Base.{u}} {P : Ordinary.{u}}

theorem fixed {T : Type u} (v : ∀ {J : Cubeᵒᵖ}, (I ⟶ J) → Chain.Weight J → T)
    (h : ∀ {J K : Cubeᵒᵖ} (k : I ⟶ J) (l : J ⟶ K) (r), v k r = v (k ≫ l) (Cube.comp l.unop r))
    (r s : Chain.Weight I) : v (𝟙 I) r = v (𝟙 I) s := by
  have e (t : Chain.Weight I) := h (dropOpp I) (specializeOpp I t) (Cube.fresh I.unop)
  have w (t : Chain.Weight I) : dropOpp I ≫ specializeOpp I t = 𝟙 I :=
    Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) t)
  simp only [w, show ∀ t : Chain.Weight I, Cube.comp (specializeOpp I t).unop (Cube.fresh I.unop) = t
    from Cube.pair_fresh (Cube.identity I.unop)] at e
  exact (e r).symm.trans (e s)

theorem move_id_cube (x : Value (embed.obj A) X I) (k : I ⟶ J) :
    move x (𝟙 X) k = (show A.obj X from x) := by
  change A.map (𝟙 X) x = x
  rw [A.map_id]
  rfl

def compose (A : Base.{u}) : Composition (toUnit (embed.obj A)) where
  comp _ _ b := b.cap

theorem compose_lawful (A : Base.{u}) : (compose A).Lawful where
  over _ _ _ := by rfl
  uniform _ _ _ _ := rfl
  full {P} L φ b {X I} x hx := by
    have u {J : Cubeᵒᵖ} (k : I ⟶ J) : Face.Full (φ.val (move x (𝟙 _) k)) := by
      rw [← φ.natural]
      exact Face.full_substitute _ _ hx
    have h := fixed (T := A.obj X) (fun k r => b.tube _ (u k) r) (by
      intro J K k l r
      have w := b.natural _ (u k) r (𝟙 _) l (by rw [move_move, Category.id_comp]; exact u _)
      rw [move_id_cube] at w
      simpa only [move_move, Category.id_comp] using! w)
    simpa only [move_id, b.bottom] using! h (Cube.endpoint _ false) (Cube.endpoint _ true)
end SquareKit.Cubical.SmoothModes.ConstantCube

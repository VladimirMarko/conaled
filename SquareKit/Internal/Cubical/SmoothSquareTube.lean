import SquareKit.Internal.Cubical.SmoothExtentPart
import SquareKit.Internal.Cubical.SmoothVerticalComposition
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Two opposite walls together with a prescribed square on a face.
The naturality proof includes restrictions making that face full. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {P Q A : Ordinary.{u}} {φ : Extent P}

structure SquareTube (φ : Extent P) (A : Ordinary.{u}) where
  wall : Bool → Line P A
  inner : Line (cylinder φ.part) A
  agree : ∀ i, Line.fromTrace (inner.atEnd i) = (wall i).reindex φ.incl

namespace SquareTube
variable (T : SquareTube φ A)

open Classical in
def tube (z : Value (cylinder P) X I) (s : Chain.Weight I) : Value A X I :=
  if h : Face.Full (φ.val z.x) then
    T.inner.val (X := X) (I := I) ⟨⟨z.x, h⟩, rfl, s⟩ z.r
  else (T.wall (if z.r = Cube.endpoint _ false then false else true)).val z.x s

theorem tube_full (z : Value (cylinder P) X I) (s : Chain.Weight I) (hx : Face.Full (φ.val z.x)) :
    T.tube z s = T.inner.val (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r := by
  unfold tube
  rw [dite_eq_left hx]

theorem tube_end (z : Value (cylinder P) X I) (s : Chain.Weight I) (i : Bool)
    (e : z.r = Cube.endpoint _ i) : T.tube z s = (T.wall i).val z.x s := by
  unfold tube
  split
  next h =>
    rw [e]
    exact congrArg (fun L : Line φ.part A => L.val (X := X) (I := I) ⟨z.x, h⟩ s) (T.agree i)
  next =>
    cases i
    · rw [ite_eq_left e]
    · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (e.symm.trans h))]

theorem natural (z : Value (cylinder P) X I) (h : Face.Full ((Vertical.extent φ).val z))
    (s : Chain.Weight I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (T.tube z s) f k = T.tube (move z f k) (Cube.comp k.unop s) := by
    rw [Side.move_eq (φ := Extent.top P) z f k]
    rcases Vertical.on_face z h with hx | ⟨i, e⟩
    · have hy : Face.Full (φ.val (move z.x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ hx
      rw [tube_full _ _ _ hx, tube_full T (Side.restrict z f k) _ hy]
      have l := (T.inner).natural (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r f k
      rw [Side.move_eq, Side.restrict, φ.part_move] at l
      exact l
    · have a : (Side.restrict z f k).r = Cube.endpoint _ i := by
        change Cube.comp k.unop z.r = _
        rw [e, Cube.comp_endpoint]
      rw [tube_end _ _ _ i e, tube_end _ _ _ i a]
      exact (T.wall i).natural z.x s f k

theorem pre (σ : Q ⟶ P) (U : SquareTube (φ.reindex σ) A)
    (k : T.inner.reindex (cylinderMap (φ.along σ)) = U.inner)
    (w : ∀ i, (T.wall i).reindex σ = U.wall i)
    (z : Value (cylinder Q) X I) (h : Face.Full ((Vertical.extent (φ.reindex σ)).val z))
    (s : Chain.Weight I) : T.tube (atLabel (cylinderMap σ) z) s = U.tube z s := by
  rcases Vertical.on_face (φ := φ.reindex σ) z h with hx | ⟨i, e⟩
  · rw [tube_full T (atLabel (cylinderMap σ) z) _ hx, tube_full U z _ hx]
    exact congrArg (fun M : Line (cylinder (φ.reindex σ).part) A =>
      M.val (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r) k
  · rw [tube_end T (atLabel (cylinderMap σ) z) _ i e, tube_end U z _ i e]
    exact congrArg (fun K : Line Q A => K.val z.x s) (w i)

end SquareTube
end SquareKit.Cubical.SmoothModes

import SquareKit.Internal.Cubical.SmoothTransportCorrection
import SquareKit.Internal.Cubical.SmoothVerticalComposition

/-! A final backward box extends the entire prescribed path. Both the lift
and its witness commute with arbitrary changes of parameter. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Transport
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {P Q W A : Ordinary.{u}} {π : A ⟶ W} {F : Composition π}
  {L : Line P W} {φ : Extent P}

namespace Problem
variable (d : Problem F L φ) (hF : F.Lawful)
include hF

abbrev wall (hF : F.Lawful) (i : Bool) := if i then d.forward hF else d.down hF

open Classical in
def tube (hF : F.Lawful) (z : Value (cylinder P) X I) (s : Chain.Weight I) : Value A X I :=
  if h : Face.Full (φ.val z.x) then
    (d.correction hF).val (X := X) (I := I) ⟨⟨z.x, h⟩, rfl, s⟩ z.r
  else (d.wall hF (if z.r = Cube.endpoint _ false then false else true)).val z.x s

theorem tube_full (z : Value (cylinder P) X I) (s : Chain.Weight I) (hx : Face.Full (φ.val z.x)) :
    d.tube hF z s = (d.correction hF).val (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r := by
  unfold tube
  rw [dite_eq_left hx]

theorem tube_end (z : Value (cylinder P) X I) (s : Chain.Weight I) (i : Bool)
    (e : z.r = Cube.endpoint _ i) : d.tube hF z s = (d.wall hF i).val z.x s := by
  unfold tube
  split
  next h =>
    rw [e]
    cases i
    · let x : Value φ.part X I := ⟨z.x, h⟩
      let y : Value (cylinder φ.part) X I := ⟨x, rfl, s⟩
      exact (congrArg (fun m => atLabel m y) (F.fill_start
        (box d.back d.p (F.returnLine_over hF d.ht) d.above d.start) hF)).trans
        (congrArg (fun m : Line φ.part A => m.val x s) (d.down_face hF)).symm
    · exact (F.fill_tube (d.forwardBox hF) hF z.x h s).symm
  next =>
    cases i
    · rw [ite_eq_left e]
    · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (e.symm.trans h))]

theorem wall_over (i : Bool) : (d.wall hF i).Above π L := by
  cases i
  · exact F.returnLine_over hF _
  · exact fun x s => F.fill_over _ hF x s

theorem wall_finish (i : Bool) : (d.wall hF i).atEnd true = d.lift hF := by
  cases i
  · exact F.returnLine_start hF _
  · rfl

def finalBox (hF : F.Lawful) :
    EndBox π (L.reindex (parameter (Extent.top P))) (Vertical.extent φ) where
  cap := parameter (Extent.top P) ≫ d.lift hF
  start := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (d.lift_over hF))
  tube z _ s := d.tube hF z s
  over {X I} z h s := by
    rcases Vertical.on_face z h with hx | ⟨i, e⟩
    · rw [tube_full _ _ _ _ hx]
      exact F.fill_over (box d.back d.p (F.returnLine_over hF d.ht) d.above d.start) hF
        (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r
    · rw [tube_end _ _ _ _ i e]
      exact d.wall_over hF i z.x s
  top {X I} z h := by
    rcases Vertical.on_face z h with hx | ⟨i, e⟩
    · rw [tube_full _ _ _ _ hx]
      exact (d.right hF (X := X) (I := I) ⟨z.x, hx⟩ _).trans
        (congrArg (fun m : φ.part ⟶ A => atLabel m (X := X) (I := I) ⟨z.x, hx⟩) (d.lift_face hF)).symm
    · rw [tube_end _ _ _ _ i e]
      exact congrArg (fun m => atLabel m z.x) (d.wall_finish hF i)
  natural {X Y I J} z h s f k _ := by
    rw [Side.move_eq (φ := Extent.top P) z f k]
    rcases Vertical.on_face z h with hx | ⟨i, e⟩
    · have hy : Face.Full (φ.val (move z.x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ hx
      rw [tube_full _ _ _ _ hx, tube_full d hF (Side.restrict z f k) _ hy]
      have l := (d.correction hF).natural (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, s⟩ z.r f k
      rw [Side.move_eq, Side.restrict, φ.part_move] at l
      exact l
    · have a : (Side.restrict z f k).r = Cube.endpoint _ i := by
        change Cube.comp k.unop z.r = _
        rw [e, Cube.comp_endpoint]
      rw [tube_end _ _ _ _ i e, tube_end _ _ _ _ i a]
      exact (d.wall hF i).natural z.x s f k

def path (hF : F.Lawful) : Line P A :=
  Line.fromTrace ((F.backwards (d.finalBox hF)).atEnd false)

theorem path_over : (d.path hF).Above π (Line.const (L.atEnd false)) := by
  intro X I x j
  exact F.backwards_over (d.finalBox hF) hF (X := X) (I := I) ⟨x, rfl, j⟩ _

theorem path_end (i : Bool) : (d.path hF).atEnd i = (d.wall hF i).atEnd false := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let z : Value (cylinder P) X I := ⟨x, rfl, Cube.endpoint _ i⟩
  have h : Face.Full ((Vertical.extent φ).val z) :=
    (Face.full_join _ _).mpr (.inr (Vertical.edge_end x i))
  exact (F.backwards_tube (d.finalBox hF) hF z h _).trans (d.tube_end hF z _ i rfl)

theorem path_start : (d.path hF).atEnd false = (d.down hF).atEnd false := d.path_end hF false
theorem path_finish : (d.path hF).atEnd true = d.a :=
  (d.path_end hF true).trans (F.fill_start (d.forwardBox hF) hF)

theorem path_face : (d.path hF).reindex φ.incl = d.p := by
  apply Line.ext
  intro X I x j
  let z : Value (cylinder P) X I := ⟨x.val, rfl, j⟩
  have h : Face.Full ((Vertical.extent φ).val z) :=
    (Face.full_join _ _).mpr (.inl x.property)
  exact (F.backwards_tube (d.finalBox hF) hF z h _).trans
    ((d.tube_full hF z _ x.property).trans (d.left hF x j))

theorem back_pre (σ : Q ⟶ P) :
    d.back.reindex (φ.along σ) = (d.reindex hF σ).back :=
  F.backwards_uniform _ hF _

theorem correction_pre (σ : Q ⟶ P) :
    (d.correction hF).reindex (sideChange (Extent.top φ.part) (φ.along σ)) =
    (d.reindex hF σ).correction hF := by
  unfold correction
  rw [F.fill_uniform _ hF]
  congr 1
  apply Box.ext
  · exact congrArg Line.traceMap (d.back_pre hF σ)
  · intro X I x hx j
    exact congrArg (fun K => side K (d.reindex hF σ).p x j) (d.back_pre hF σ)

theorem forward_pre (σ : Q ⟶ P) :
    (d.forward hF).reindex σ = (d.reindex hF σ).forward hF := by
  unfold forward
  rw [F.fill_uniform _ hF]
  congr 1
  apply Box.ext
  · rfl
  intro X I x hx i
  exact congrArg (fun M : Line (cylinder (φ.reindex σ).part) A =>
    M.val (X := X) (I := I) ⟨⟨x, hx⟩, rfl, i⟩ (Cube.endpoint _ true)) (d.correction_pre hF σ)

theorem lift_pre (σ : Q ⟶ P) : σ ≫ d.lift hF = (d.reindex hF σ).lift hF :=
  congrArg (fun K => Line.atEnd K true) (d.forward_pre hF σ)

theorem down_pre (σ : Q ⟶ P) :
    (d.down hF).reindex σ = (d.reindex hF σ).down hF := by
  refine (F.backwards_uniform (Composition.emptyEndBox (d.lift_over hF)) hF σ).trans ?_
  exact SectionSpace.returnLine_congr F
    (u := ((Composition.emptyEndBox (d.lift_over hF)).reindex σ).start)
    (v := (d.reindex hF σ).lift_over hF) rfl (d.lift_pre hF σ)

theorem path_pre (σ : Q ⟶ P) :
    (d.path hF).reindex σ = (d.reindex hF σ).path hF := by
  let m := sideChange (Extent.top P) σ
  have e : ((d.finalBox hF).reverse.reindex m) = ((d.reindex hF σ).finalBox hF).reverse := by
    apply Box.ext
    · exact congrArg (parameter (Extent.top Q) ≫ ·) (d.lift_pre hF σ)
    intro X I z h s
    change d.tube hF (atLabel m z) (Chain.reverse s) =
      (d.reindex hF σ).tube hF z (Chain.reverse s)
    rcases Vertical.on_face (φ := φ.reindex σ) z h with hx | ⟨i, k⟩
    · rw [tube_full d hF (atLabel m z) _ hx, tube_full (d.reindex hF σ) hF z _ hx]
      exact congrArg (fun M : Line (cylinder (φ.reindex σ).part) A =>
        M.val (X := X) (I := I) ⟨⟨z.x, hx⟩, rfl, Chain.reverse s⟩ z.r) (d.correction_pre hF σ)
    · rw [tube_end d hF (atLabel m z) _ i k, tube_end (d.reindex hF σ) hF z _ i k]
      have p : (d.wall hF i).reindex σ = (d.reindex hF σ).wall hF i := by
        cases i
        · exact d.down_pre hF σ
        · exact d.forward_pre hF σ
      exact congrArg (fun K : Line Q A => K.val z.x (Chain.reverse s)) p
  have q := (F.fill_uniform _ hF m).trans (congrArg F.fill e)
  exact congrArg (fun M => Line.fromTrace (M.reverse.atEnd false)) q

end Problem
end SquareKit.Cubical.SmoothModes.Transport

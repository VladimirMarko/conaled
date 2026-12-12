import SquareKit.Internal.Cubical.SmoothSquareTube
import SquareKit.Internal.Cubical.SmoothGlueFiber

/-! The two inverse homotopies occupy adjacent edges of a square.
The fourth edge is the corrected input for backward filling. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {P Q A T W : Ordinary.{u}} {φ : Extent P} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A}

structure VerticalInverse (t : T ⟶ W) (a : A ⟶ W) (e : T ⟶ A) where
  over : e ≫ a = t
  inv : A ⟶ T
  inv_over : inv ≫ t = a
  left : Line T T
  left_over : left.Above t (Line.const t)
  left_start : left.atEnd false = e ≫ inv
  left_finish : left.atEnd true = 𝟙 T
  right : Line A A
  right_over : right.Above a (Line.const a)
  right_start : right.atEnd false = inv ≫ e
  right_finish : right.atEnd true = 𝟙 A

namespace VerticalInverse
variable (v : VerticalInverse t a e) (d : PartialFiber a e φ) {F : Composition a} (hF : F.Lawful)
include v in
theorem y_over : d.y ≫ t = φ.incl ≫ d.b ≫ a := by
  rw [← v.over, d.over]

abbrev bottom := (v.left.reindex d.y).post e
abbrev sideLine (i : Bool) := if i then d.path else v.right.reindex (d.y ≫ e)

theorem side_over (i : Bool) :
    (v.sideLine d i).Above a (Line.const (φ.incl ≫ d.b ≫ a)) := by
  cases i
  · rw [← d.over]
    exact fun x r => v.right_over (atLabel (d.y ≫ e) x) r
  · exact d.above

theorem side_start (i : Bool) :
    (v.sideLine d i).atEnd false = (v.bottom d).atEnd i := by
  cases i
  · change (d.y ≫ e) ≫ v.right.atEnd false = (d.y ≫ v.left.atEnd false) ≫ e
    rw [v.right_start, v.left_start, Category.assoc, Category.assoc, Category.assoc]
  · change d.path.atEnd false = (d.y ≫ v.left.atEnd true) ≫ e
    rw [v.left_finish, Category.comp_id, d.start]

open Classical in
def firstBox : Box a (Line.const (parameter (Extent.top φ.part) ≫ φ.incl ≫ d.b ≫ a))
    (edge φ.part) where
  cap := (v.bottom d).traceMap
  start := by
    rw [← v.y_over d]
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    exact (congrArg (fun m => atLabel m (v.left.val (atLabel d.y z.x) z.r)) v.over).trans
      (v.left_over (atLabel d.y z.x) z.r)
  tube z _ s := (v.sideLine d (if z.r = Cube.endpoint _ false then false else true)).val z.x s
  over z _ s := v.side_over d _ z.x s
  bottom z h := by
    rcases cases_edge z h with l | l
    · rw [ite_eq_left l]
      exact (congrArg (fun f => atLabel f z.x) (v.side_start d false)).trans
        (congrArg ((v.bottom d).val z.x) l.symm)
    · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (l.symm.trans h))]
      exact (congrArg (fun f => atLabel f z.x) (v.side_start d true)).trans
        (congrArg ((v.bottom d).val z.x) l.symm)
  natural z h s f k _ := by
    rw [Side.move_eq (φ := Extent.top φ.part) z f k]
    have r : ∀ i, z.r = Cube.endpoint _ i → (Side.restrict z f k).r = Cube.endpoint _ i := by
      intro i l
      change Cube.comp k.unop z.r = _
      rw [l, Cube.comp_endpoint]
    rcases cases_edge z h with l | l
    · rw [ite_eq_left l, ite_eq_left (r false l)]
      exact (v.sideLine d false).natural z.x s f k
    · rw [ite_eq_right (fun h => Raw.endpoint_ne _ (l.symm.trans h)),
        ite_eq_right (fun h => Raw.endpoint_ne _ ((r true l).symm.trans h))]
      exact (v.sideLine d true).natural z.x s f k

def correction := F.fill (v.firstBox d)

abbrev corrected (F : Composition a) := Line.fromTrace ((v.correction d (F := F)).atEnd true)
include hF

open Classical in
theorem correction_side (i : Bool) (x : Value φ.part X I) (r : Chain.Weight I) :
    (v.correction d (F := F)).val (X := X) (I := I) ⟨x, rfl, Cube.endpoint _ i⟩ r =
      (v.sideLine d i).val x r := by
  refine (F.fill_tube (v.firstBox d) hF _ (Vertical.edge_end x i) r).trans ?_
  change (v.sideLine d (if
    Cube.endpoint I.unop i = Cube.endpoint I.unop false then false else true)).val x r = _
  cases i
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (Raw.endpoint_ne _)]

theorem corrected_start : (v.corrected d F).atEnd false = d.y ≫ e := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (v.correction_side d hF false x _).trans
    (congrArg (fun f => atLabel f (atLabel (d.y ≫ e) x)) v.right_finish)

theorem corrected_finish : (v.corrected d F).atEnd true = φ.incl ≫ d.b := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (v.correction_side d hF true x _).trans (congrArg (fun f => atLabel f x) d.finish)

theorem correction_pre (σ : Q ⟶ P) :
    (v.correction d (F := F)).reindex (cylinderMap (φ.along σ)) =
      v.correction (d.pre σ) (F := F) := by
  unfold correction
  rw [F.fill_uniform _ hF]
  congr 1
  apply Box.ext
  · rfl
  intro X I z h r
  have k (i : Bool) : (v.sideLine d i).reindex (φ.along σ) = v.sideLine (d.pre σ) i := by
    cases i <;> rfl
  classical
  exact congrArg (fun K : Line (φ.reindex σ).part A => K.val z.x r)
    (k (if z.r = Cube.endpoint _ false then false else true))

def backBox (hF : F.Lawful) : EndBox a (Line.const (d.b ≫ a)) φ where
  cap := d.b
  start := rfl
  tube x h i := (v.corrected d F).val ⟨x, h⟩ i
  over {X I} x h i := F.fill_over (v.firstBox d) hF (X := X) (I := I) ⟨⟨x, h⟩, rfl, i⟩ _
  natural {X Y I J} x h i f k _ := by
    have l := (v.corrected d F).natural (X := X) (I := I) ⟨x, h⟩ i f k
    rw [φ.part_move] at l
    exact l
  top {X I} x h := congrArg (fun m : φ.part ⟶ A => atLabel m (X := X) (I := I) ⟨x, h⟩)
    (v.corrected_finish d hF)

abbrev back (hF : F.Lawful) := F.backwards (v.backBox d hF)
abbrev center (hF : F.Lawful) := (v.back d hF).atEnd false

theorem center_face : φ.incl ≫ v.center d hF = d.y ≫ e := by
  refine Eq.trans ?_ (v.corrected_start d hF)
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact F.backwards_tube (v.backBox d hF) hF x.val x.property _

def forwardBox (hF : F.Lawful) : Box t (Line.const (d.b ≫ a)) φ where
  cap := v.center d hF ≫ v.inv
  start := by
    rw [Category.assoc, v.inv_over]
    exact Line.Above.atEnd (K := v.back d hF) (L := Line.const (d.b ≫ a))
      (F.backwards_over (v.backBox d hF) hF) false
  tube x h i := v.left.val (atLabel d.y ⟨x, h⟩) i
  over {X I} x h i := (v.left_over _ _).trans
    (congrArg (fun m : φ.part ⟶ W => atLabel m (X := X) (I := I) ⟨x, h⟩) (v.y_over d))
  natural {X Y I J} x h i f k _ := by
    have l := (v.left.reindex d.y).natural (X := X) (I := I) ⟨x, h⟩ i f k
    rw [φ.part_move] at l
    exact l
  bottom {X I} x h := by
    have k : d.y ≫ v.left.atEnd false = φ.incl ≫ v.center d hF ≫ v.inv := by
      rw [v.left_start, ← Category.assoc φ.incl, v.center_face, Category.assoc]
    exact congrArg (fun m : φ.part ⟶ T => atLabel m (X := X) (I := I) ⟨x, h⟩) k

theorem back_pre (σ : Q ⟶ P) : (v.back d hF).reindex σ = v.back (d.pre σ) hF := by
  have k : ((v.backBox d hF).reverse.reindex σ) = (v.backBox (d.pre σ) hF).reverse := by
    apply Box.ext
    · rfl
    intro X I x hx i
    exact congrArg (fun M : Line (cylinder (φ.reindex σ).part) A =>
      M.val (X := X) (I := I) ⟨⟨x, hx⟩, rfl, Chain.reverse i⟩ (Cube.endpoint _ true))
      (v.correction_pre d hF σ)
  exact congrArg Line.reverse ((F.fill_uniform _ hF σ).trans (congrArg F.fill k))

variable {G : Composition t} (hG : G.Lawful)
abbrev forward (hF : F.Lawful) (G : Composition t) := G.fill (v.forwardBox d hF)
abbrev lift (hF : F.Lawful) (G : Composition t) := (v.forward d hF G).atEnd true
include hG

theorem forward_pre (σ : Q ⟶ P) :
    (v.forward d hF G).reindex σ = v.forward (d.pre σ) hF G := by
  unfold forward
  rw [G.fill_uniform _ hG]
  congr 1
  apply Box.ext
  · exact congrArg (fun K : Line Q A => K.atEnd false ≫ v.inv) (v.back_pre d hF σ)
  · intros
    rfl

theorem lift_face : φ.incl ≫ v.lift d hF G = d.y := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (G.fill_tube (v.forwardBox d hF) hG x.val x.property _).trans
    (congrArg (fun m => atLabel m (atLabel d.y x)) v.left_finish)

end VerticalInverse
end SquareKit.Cubical.SmoothModes

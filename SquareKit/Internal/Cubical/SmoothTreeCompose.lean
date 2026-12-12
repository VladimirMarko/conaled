import SquareKit.Internal.Cubical.SmoothTreeTransport
import SquareKit.Internal.Cubical.SmoothTreeHcomp
import SquareKit.Internal.Cubical.FaceEndpoints

/-! Dependent composition from transport and homogeneous composition
(Coquand, Huber and Mörtberg, Lemma 5). Push the side at r along the
tail s ↦ r ∨ s, fixing the top face, before composing at the far end. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cube
def join {I : Cube} (r s : Hom I ⟨1⟩) : Hom I ⟨1⟩ :=
  Quotient.map₂ (fun r s k => Expr.join (r k) (s k))
    (by intro r r' h s s' e i; exact Expr.Conv.join (h i) (e i)) r s

theorem comp_join {I J : Cube} (f : Hom I J) (r s : Hom J ⟨1⟩) :
    comp f (join r s) = join (comp f r) (comp f s) := by
  refine Quotient.inductionOn₃ f r s ?_
  intros
  rfl

theorem join_zero {I : Cube} (r : Hom I ⟨1⟩) : join r (endpoint I false) = r := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => Expr.Conv.join_zero (r i))

theorem join_one {I : Cube} (r : Hom I ⟨1⟩) : join r (endpoint I true) = endpoint I true := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => Expr.Conv.join_one (r i))

theorem one_join {I : Cube} (r : Hom I ⟨1⟩) : join (endpoint I true) r = endpoint I true := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => (Expr.Conv.join_comm _ _).trans (.join_one (r i)))

end SquareKit.Cubical.Cube

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A P Q R W : Ordinary.{u}}

structure Coordinate (P : Ordinary.{u}) where
  val : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value P X I → Chain.Weight I
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I)
    (f : X ⟶ Y) (k : I ⟶ J), Cube.comp k.unop (val x) = val (move x f k)

def Coordinate.reindex (r : Coordinate P) (σ : Q ⟶ P) : Coordinate Q where
  val x := r.val (atLabel σ x)
  natural x f k := by rw [r.natural, label_move]

def Coordinate.endpt (P : Ordinary.{u}) (b : Bool) : Coordinate P where
  val _ := Cube.endpoint _ b
  natural _ _ _ := Cube.comp_endpoint _ _

def Coordinate.wall (r : Coordinate P) (b : Bool) : Extent P where
  val x := Face.endpoint (r.val x) b
  natural x f k := by rw [Face.endpoint_substitute, r.natural]

def Line.eval (L : Line P W) (r : Coordinate P) : P ⟶ W :=
  transformation (fun x => L.val x (r.val x)) (by intros; rw [L.natural, r.natural])

def Line.tail (L : Line P W) (r : Coordinate P) : Line P W where
  val x s := L.val x (Cube.join (r.val x) s)
  natural x s f k := by rw [L.natural, Cube.comp_join, r.natural]

theorem Line.tail_fixed (L : Line P W) (r : Coordinate P) : (L.tail r).Fixed (r.wall true) := by
  intro X I x h s
  have e := (Face.full_endpoint_iff _ _).mp h
  simp only [tail, e, Cube.one_join]

theorem Line.tail_start (L : Line P W) (r : Coordinate P) :
    (L.tail r).atEnd false = L.eval r := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (L.val x) (Cube.join_zero _)

theorem Line.tail_finish (L : Line P W) (r : Coordinate P) :
    (L.tail r).atEnd true = L.atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (L.val x) (Cube.join_one _)

namespace Transport
variable {π : A ⟶ W} (F : Transport π) (L : Line P W) (r : Coordinate P) {a : P ⟶ A}

def push (ha : a ≫ π = L.eval r) : P ⟶ A :=
  F.go (L.tail r) (r.wall true) (L.tail_fixed r) a (ha.trans (L.tail_start r).symm)

theorem push_over (hF : F.Lawful) (ha : a ≫ π = L.eval r) :
    F.push L r ha ≫ π = L.atEnd true :=
  (hF.over _ _ _ _ _).trans (L.tail_finish r)

theorem push_full (hF : F.Lawful) (ha : a ≫ π = L.eval r) (h : (r.wall true).Full) :
    F.push L r ha = a := hF.full _ _ _ _ _ h

theorem push_uniform (hF : F.Lawful) (ha : a ≫ π = L.eval r) (σ : Q ⟶ P) :
    σ ≫ F.push L r ha = F.push (L.reindex σ) (r.reindex σ)
      (show (σ ≫ a) ≫ π = _ by rw [Category.assoc, ha]; rfl) :=
  hF.uniform _ _ _ _ _ σ
end Transport

namespace Box
variable {π : A ⟶ W} {L : Line P W} {φ : Extent P}

@[ext] structure Side (φ : Extent P) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  x : Value P X I
  full : Face.Full (φ.val x)
  r : Chain.Weight I

def Side.restrict (t : Side φ X I) (f : X ⟶ Y) (k : I ⟶ J) : Side φ Y J :=
  ⟨move t.x f k, by rw [← φ.natural]; exact Face.full_substitute _ _ t.full, Cube.comp k.unop t.r⟩

theorem Side.restrict_id (t : Side φ X I) : t.restrict (𝟙 X) (𝟙 I) = t :=
  Side.ext (move_id t.x) (@Category.id_comp Cube _ I.unop ⟨1⟩ t.r)

theorem Side.restrict_comp {Z : Siteᵒᵖ} {K : Cubeᵒᵖ} (t : Side φ X I) (f : X ⟶ Y) (k : I ⟶ J)
    (g : Y ⟶ Z) (l : J ⟶ K) :
    (t.restrict f k).restrict g l = t.restrict (f ≫ g) (k ≫ l) :=
  Side.ext (move_move _ _ _ _ _) (Category.assoc l.unop k.unop t.r).symm

def sides (φ : Extent P) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := Side φ x.1 x.2
    map f := TypeCat.ofHom fun t => t.restrict f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ Side.restrict_id
    map_comp f g := ConcreteCategory.hom_ext _ _ fun t =>
      (t.restrict_comp f.1 f.2 g.1 g.2).symm
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem Side.move_eq (t : Side φ X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := sides φ) t f k = t.restrict f k := by
  have e := t.restrict_comp f (𝟙 I) (𝟙 Y) k
  rw [Category.id_comp, Category.comp_id] at e
  exact e

def parameter (φ : Extent P) : sides φ ⟶ P :=
  transformation (fun t => t.x) (fun t f k => congrArg Side.x (Side.move_eq t f k).symm)

def axis (φ : Extent P) : Coordinate (sides φ) where
  val t := t.r
  natural t f k := congrArg Side.r (Side.move_eq t f k).symm

def sectionOn (φ : Extent P) (σ : Q ⟶ P) (h : (φ.reindex σ).Full) (r : Coordinate Q) :
    Q ⟶ sides φ :=
  transformation (W := sides φ) (fun x => ⟨atLabel σ x, h x, r.val x⟩) (by
    intro X Y I J x f k
    refine (Side.move_eq _ f k).trans ?_
    exact Side.ext (label_move σ x f k).symm (r.natural x f k))

def sideMap (b : Box π L φ) : sides φ ⟶ A :=
  transformation (P := sides φ) (fun t => b.tube t.x t.full t.r) (by
    intro X Y I J t f k
    refine Eq.trans ?_ (congrArg (fun s : Side φ Y J => b.tube s.x s.full s.r) (Side.move_eq t f k).symm)
    exact b.natural _ _ _ _ _ _)

theorem sideMap_over (b : Box π L φ) : b.sideMap ≫ π = (L.reindex (parameter φ)).eval (axis φ) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact b.over _ _ _

def faceMap (φ : Extent P) (b : Bool) : sides φ ⟶ sides φ :=
  sectionOn φ (parameter φ) (fun t => t.full) (.endpt _ b)

theorem sideMap_bottom (b : Box π L φ) : faceMap φ false ≫ b.sideMap = parameter φ ≫ b.cap := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact b.bottom _ _

variable (F : Transport π) (b : Box π L φ)

def pushed : sides φ ⟶ A := F.push _ _ b.sideMap_over

theorem pushed_top (hF : F.Lawful) :
    faceMap φ true ≫ pushed F b = faceMap φ true ≫ b.sideMap := by
  refine (F.push_uniform _ _ hF b.sideMap_over _).trans ?_
  apply F.push_full _ _ hF
  intro X I t
  exact (Face.full_endpoint_iff _ _).mpr rfl

def pushedCap : P ⟶ A := F.push L (Coordinate.endpt P false) b.start

theorem pushed_bottom (hF : F.Lawful) :
    faceMap φ false ≫ pushed F b = parameter φ ≫ pushedCap F b := by
  refine (F.push_uniform _ _ hF b.sideMap_over _).trans ?_
  refine Eq.trans ?_ (F.push_uniform L (Coordinate.endpt P false) hF b.start (parameter φ)).symm
  congr 1
  exact sideMap_bottom b

theorem pushed_over (hF : F.Lawful) :
    pushed F b ≫ π = parameter φ ≫ L.atEnd true := F.push_over _ _ hF b.sideMap_over

def pushedBox (hF : F.Lawful) : Box π (Line.const (L.atEnd true)) φ where
  cap := pushedCap F b
  start := F.push_over L (Coordinate.endpt P false) hF b.start
  tube x hx r := atLabel (pushed F b) (X := _) (I := _) ⟨x, hx, r⟩
  over {X I} x h r := congrArg (fun a : sides φ ⟶ W => atLabel a (X := X) (I := I) ⟨x, h, r⟩)
    (pushed_over F b hF)
  natural x hx r f k h' := by
    let t : Side φ _ _ := ⟨x, hx, r⟩
    exact (label_move (pushed F b) t f k).symm.trans
      (congrArg (atLabel (pushed F b)) (Side.move_eq t f k))
  bottom {X I} x h :=
    congrArg (fun a : sides φ ⟶ A => atLabel a (X := X) (I := I) ⟨x, h, Cube.endpoint _ false⟩)
      (pushed_bottom F b hF)

theorem pushedBox_top (hF : F.Lawful) (x : Value P X I) (h : Face.Full (φ.val x)) :
    (pushedBox F b hF).tube x h (Cube.endpoint _ true) = b.tube x h (Cube.endpoint _ true) :=
  congrArg (fun a : sides φ ⟶ A => atLabel a (X := X) (I := I) ⟨x, h, Cube.endpoint _ true⟩)
    (pushed_top F b hF)

def sideChange (φ : Extent P) (σ : Q ⟶ P) : sides (φ.reindex σ) ⟶ sides φ :=
  sectionOn φ (parameter (φ.reindex σ) ≫ σ) (fun t => t.full) (axis _)

theorem pushed_reindex (hF : F.Lawful) (σ : Q ⟶ P) :
    sideChange φ σ ≫ pushed F b = pushed F (b.reindex σ) :=
  F.push_uniform _ _ hF b.sideMap_over _

theorem pushedBox_reindex (hF : F.Lawful) (σ : Q ⟶ P) :
    (pushedBox F b hF).reindex σ = pushedBox F (b.reindex σ) hF := by
  have cap : σ ≫ pushedCap F b = pushedCap F (b.reindex σ) :=
    F.push_uniform L (Coordinate.endpt P false) hF b.start σ
  have tube := pushed_reindex F b hF σ
  unfold pushedBox Box.reindex
  congr 1
  funext X I x h r
  exact congrArg (fun a : sides (φ.reindex σ) ⟶ A =>
    atLabel a (X := X) (I := I) ⟨x, h, r⟩) tube

end Box

namespace Transport
variable {π : A ⟶ W} (F : Transport (baseMap π))

/-- The homogeneous tree constructor only needs transport on trees
to assemble a dependent composition. -/
def composeTrees (hF : F.Lawful) : Composition (baseMap π) where
  comp L _ b := Homogeneous.top (p := L.atEnd true) (b.pushedBox F hF)

theorem composeTrees_lawful (hF : F.Lawful) : (F.composeTrees hF).Lawful where
  over L φ b := Homogeneous.top_over _
  full {_} L φ b {_ _} x h :=
    (Homogeneous.result_full _ x h).trans (Box.pushedBox_top _ _ _ x h)
  uniform L φ b σ := by
    unfold composeTrees
    dsimp only
    refine (Homogeneous.uniform _ σ).trans ?_
    exact congrArg (fun c : Box (baseMap π) (Line.const (σ ≫ L.atEnd true)) (φ.reindex σ) =>
      Homogeneous.top c) (Box.pushedBox_reindex _ b hF σ)

end Transport

namespace Composition
variable {π : A ⟶ W} (F : Composition π)

def onTrees (hF : F.Lawful) : Composition (baseMap π) :=
  (F.transport.onTrees (transport_lawful hF)).composeTrees
    (Transport.onTrees_lawful _ (transport_lawful hF))

theorem onTrees_lawful (hF : F.Lawful) : (F.onTrees hF).Lawful :=
  Transport.composeTrees_lawful _ (Transport.onTrees_lawful _ (transport_lawful hF))

end Composition

end SquareKit.Cubical.SmoothModes

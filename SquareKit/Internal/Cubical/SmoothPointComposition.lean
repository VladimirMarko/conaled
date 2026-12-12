import SquareKit.Internal.Cubical.SmoothFromNative
import SquareKit.Internal.Cubical.SmoothPointDeformation

/-! Carry composition from the constant family to its codiscrete image
by evaluating the given box at the point, then transposing back. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf Limits
universe u
namespace Points
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {P Q : Ordinary.{u}} {B C : Context.{u}}
abbrev space (B : Context.{u}) := pointMode.directImage.obj B
abbrev arrow (p : B ⟶ C) := pointMode.directImage.map p
abbrev here := op point
abbrev read (B : Context.{u}) (f : X ⟶ here) :
    (space B).obj X ⟶ B := Pi.π (fun _ : X ⟶ here => B) f

def coord (b : Value (space B) X I) (f : X ⟶ here) : B.obj I := (read B f).app I b

theorem coord_move (b : Value (space B) X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ here) :
    coord (move b f k) g = B.map k (coord b (f ≫ g)) := by
  rw [show coord (move b f k) g = coordinates B Y J (move b f k) g from (coord_apply _ _).symm]
  unfold move
  rw [coord_cube, coord_smooth, coord_apply]
  rfl

theorem coord_arrow (p : B ⟶ C) (b : Value (space B) X I) (f : X ⟶ here) :
    coord (atLabel (arrow p) b) f = p.app I (coord b f) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_comp_π (fun g : X ⟶ here => read B g ≫ p) f) I) b

theorem coord_ext {b c : Value (space B) X I} (e : ∀ f, coord b f = coord c f) : b = c := by
  apply (coordinates B X I).injective
  funext f
  rw [coord_apply, coord_apply]
  exact e f

def assemble (v : P.obj here ⟶ B) : P ⟶ space B :=
  pointMode.adjunction.homEquiv P B v

set_option backward.isDefEq.respectTransparency false in
theorem coord_assemble (v : P.obj here ⟶ B) (x : Value P X I) (f : X ⟶ here) :
    coord (atLabel (assemble v) x) f = v.app I ((P.map f).app I x) := by
  have e : (assemble v).app X ≫ read B f = P.map f ≫ v := by
    change (pointMode.adjunction.unit.app P).app X ≫ (arrow v).app X ≫ read B f = _
    rw [show (arrow v).app X ≫ read B f = read (P.obj here) f ≫ v from
      Pi.lift_comp_π (fun g : X ⟶ here => read _ g ≫ v) f, ← Category.assoc]
    exact congrArg (· ≫ v) (unit_projection P X.unop f.unop)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e I) x

abbrev atPoint (P : Ordinary.{u}) := constantMode.inverseImage.obj (P.obj here)

theorem move_here (x : Value P here I) (k : I ⟶ J) :
    move x (𝟙 here) k = (P.obj here).map k x := by
  unfold move
  rw [P.map_id]
  rfl

variable {p : B ⟶ C} {L : Line P (space C)} {φ : Extent P}

set_option backward.isDefEq.respectTransparency false
def line (L : Line P (space C)) : Line (atPoint P) (constantMode.inverseImage.obj C) where
  val x r := coord (L.val (X := here) x r) (𝟙 here)
  natural x r f k := by
    have e := coord_move (L.val (X := here) x r) (𝟙 here) k (𝟙 here)
    rw [L.natural, move_here, Category.id_comp] at e
    exact e.symm

def extent (φ : Extent P) : Extent (atPoint P) where
  val x := φ.val (X := here) x
  natural x f k := by rw [φ.natural _ (𝟙 here), move_here]; rfl

def box (b : Box (arrow p) L φ) : Box (StageFilling.delta p) (line L) (extent φ) where
  cap := constantMode.inverseImage.map (b.cap.app here ≫ read B (𝟙 here))
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    refine (coord_arrow p (atLabel b.cap (X := here) x) (𝟙 here)).symm.trans ?_
    exact congrArg (fun a : P ⟶ space C => coord (atLabel a (X := here) x) (𝟙 here)) b.start
  tube x hx r := coord (b.tube (X := here) x hx r) (𝟙 here)
  over x hx r := (coord_arrow p _ _).symm.trans (congrArg (fun t => coord t (𝟙 here)) (b.over _ _ _))
  natural x hx r f k hy := by
    have e := coord_move (b.tube (X := here) x hx r) (𝟙 here) k (𝟙 here)
    have h : Face.Full (φ.val (move (W := P) (X := here) x (𝟙 here) k)) := by
      rw [move_here]; exact hy
    rw [b.natural _ _ _ _ _ h, Category.id_comp] at e
    revert e h
    rw [move_here]
    exact fun _ e => e.symm
  bottom x hx := congrArg (fun t => coord t (𝟙 here)) (b.bottom (X := here) x hx)

variable (F : Composition (StageFilling.delta p))

def compose : Composition (arrow p) where
  comp _ _ b := assemble ((F.comp _ _ (box b)).app here)

theorem compose_lawful (hF : F.Lawful) : (compose F).Lawful where
  over {P} L φ b := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    apply coord_ext
    intro f
    let y := (P.map f).app I x
    change coord (atLabel (arrow p) (atLabel (assemble _) x)) f =
      coord (L.val x (Cube.endpoint _ true)) f
    rw [coord_arrow, coord_assemble]
    have h := congrArg (fun a : atPoint P ⟶ constantMode.inverseImage.obj C =>
      atLabel a (X := here) (I := I) y) (hF.over _ _ (box b))
    refine h.trans ?_
    have e := coord_move (L.val x (Cube.endpoint _ true)) f (𝟙 I) (𝟙 here)
    rw [L.natural, Cube.comp_endpoint, Category.comp_id, C.map_id] at e
    unfold move at e
    rw [(P.obj here).map_id] at e
    exact e
  full {P} L φ b {X I} x h := by
    apply coord_ext
    intro f
    unfold compose
    rw [coord_assemble]
    have hy : Face.Full (φ.val (move x f (𝟙 _))) := by rw [← φ.natural]; exact h
    have e := coord_move (b.tube x h (Cube.endpoint _ true)) f (𝟙 _) (𝟙 here)
    rw [b.natural _ _ _ _ _ hy, Cube.comp_endpoint, Category.comp_id, B.map_id] at e
    revert e hy
    unfold move
    rw [(P.obj here).map_id]
    intro hy e
    exact (hF.full _ _ (box b) (X := here) ((P.map f).app _ x) hy).trans e
  uniform {P Q} L φ b σ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    apply coord_ext
    intro f
    change coord (atLabel (assemble _) (atLabel σ x)) f = coord (atLabel (assemble _) x) f
    rw [coord_assemble, coord_assemble]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (σ.naturality f) I) x
    change (σ.app here).app I ((Q.map f).app I x) = (P.map f).app I (atLabel σ x) at e
    rw [← e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (hF.uniform _ _ (box b) (constantMode.inverseImage.map (σ.app here))) here) I) ((Q.map f).app I x)
end Points
end SquareKit.Cubical.SmoothModes

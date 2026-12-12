import SquareKit.Internal.Cubical.SmoothFilling
import SquareKit.Internal.Cubical.FillingTransport

/-! Extend each native open box to the parameter of all smooth arrows
out of its stage. Read the resulting line back at the identity. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W : Ordinary.{u}} {Γ Δ : Context.{u}}

def fiberAt (π : A ⟶ W) (X : Siteᵒᵖ) : Family (W.obj X) where
  obj x := {a : Value A X x.obj // atLabel π a = x.val}
  map {x y} f := TypeCat.ofHom fun a => ⟨(A.obj X).map f.hom a.val, by
    unfold atLabel
    rw [NatTrans.naturality_apply (π.app X), show (π.app X).app x.obj a.val = x.val from a.property,
      f.map_val]⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (ConcreteCategory.congr_hom ((A.obj X).map_id x.obj) a.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (ConcreteCategory.congr_hom ((A.obj X).map_comp f.hom g.hom) a.val)

namespace StageBox
/-- The free smooth extension of a cubical parameter at X. -/
def parameter (X : Siteᵒᵖ) (Γ : Context.{u}) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj d := (X ⟶ d.1) × Γ.obj d.2
    map k := TypeCat.ofHom fun x => (x.1 ≫ k.1, Γ.map k.2 x.2)
    map_id _ := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext (Category.comp_id _) (ConcreteCategory.congr_hom (Γ.map_id _) _)
    map_comp f g := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext (Category.assoc _ _ _).symm (ConcreteCategory.congr_hom (Γ.map_comp _ _) _)
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem move_pair (x : Value (parameter X Γ) Y I) (f : Y ⟶ Z) (k : I ⟶ J) :
    move x f k = (x.1 ≫ f, Γ.map k x.2) :=
  by
    change ((x.1 ≫ f) ≫ 𝟙 Z, Γ.map k (Γ.map (𝟙 I) x.2)) = _
    rw [Category.comp_id, Γ.map_id]; rfl

def change (X : Siteᵒᵖ) (σ : Δ ⟶ Γ) : parameter X Δ ⟶ parameter X Γ :=
  transformation (P := parameter X Δ) (W := parameter X Γ) (fun x => (x.1, σ.app _ x.2))
    (fun x f k => by
      refine (move_pair (X := X) (Γ := Γ) _ f k).trans ?_
      rw [move_pair]
      exact Prod.ext rfl (σ.naturality_apply _ _).symm)

def extent (X : Siteᵒᵖ) (φ : Cofibration Γ) : Extent (parameter X Γ) where
  val x := (φ.app _ x.2).down
  natural x f k := by
    rw [move_pair]
    exact congrArg ULift.down (φ.naturality_apply k x.2).symm

def send (f : X ⟶ Y) (a : Value W X I) : Value W Y I := (W.map f).app _ a

theorem send_move (a : Value W X I) (f : X ⟶ Y) (g : Y ⟶ Z) (k : I ⟶ J) :
    move (send f a) g k = send (f ≫ g) ((W.obj X).map k a) := by
  unfold send move
  rw [NatTrans.naturality_apply (W.map (f ≫ g)), W.map_comp, NatTrans.comp_app, types_comp_apply]

theorem send_id (a : Value W X I) : send (𝟙 X) a = a := by
  unfold send
  rw [W.map_id]
  rfl

variable {π : A ⟶ W} (p : total (interval Γ) ⟶ W.obj X) {φ : Cofibration Γ}
  (b : OpenBox (reindex (fiberAt π X) p) φ)

def line : Line (parameter X Γ) W where
  val x r := send x.1 (p.app _ ⟨x.2, ⟨r⟩⟩)
  natural x r f k := by
    rw [send_move, move_pair]
    exact congrArg (send (x.1 ≫ f)) (p.naturality_apply k _).symm

def cap : parameter X Γ ⟶ A :=
  transformation (P := parameter X Γ) (W := A)
    (fun x => send x.1 (b.base.val (Γ.elementsMk _ x.2)).val)
    (fun x f k => by
      rw [send_move, move_pair]
      let m : Γ.elementsMk _ x.2 ⟶ Γ.elementsMk _ (Γ.map k x.2) := Functor.Elements.homMk k rfl
      exact congrArg (send (x.1 ≫ f)) (congrArg Subtype.val (b.base.property m)))

theorem send_over (f : X ⟶ Y) {a : Value A X I} {w : Value W X I} (e : atLabel π a = w) :
    atLabel π (send f a) = send f w := by
  subst w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality f) I) a

def box : Box π (line p) (extent X φ) where
  cap := cap p b
  start := by
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact send_over x.1 (b.base.val (Γ.elementsMk I x.2)).property
  tube {_ I} x h r := send x.1 (b.tube.val ((total (interval Γ)).elementsMk I ⟨x.2, ⟨r⟩⟩) h).val
  over {_ I} x h r := send_over x.1 (b.tube.val ((total (interval Γ)).elementsMk I ⟨x.2, ⟨r⟩⟩) h).property
  natural {_ _ I J} x h r f k h' := by
    revert h'
    rw [send_move, move_pair]
    intro h'
    let m : (total (interval Γ)).elementsMk I ⟨x.2, ⟨r⟩⟩ ⟶
        (total (interval Γ)).elementsMk J ⟨Γ.map k x.2, ⟨Cube.comp k.unop r⟩⟩ :=
      Functor.Elements.homMk k rfl
    exact congrArg (send (x.1 ≫ f)) (congrArg Subtype.val (b.tube.property m h))
  bottom {_ I} x h := congrArg (send x.1)
    (congrArg Subtype.val (b.boundary (Γ.elementsMk I x.2) h))

variable (F : Composition π) (hF : F.Lawful)

def atIdentity (L : Line (parameter X Γ) A) (x : (total (interval Γ)).Elements) :
    Value A X x.obj := L.val (X := X) (I := x.obj) (𝟙 X, x.val.1) x.val.2.down

theorem atIdentity_natural (L : Line (parameter X Γ) A)
    {x y : (total (interval Γ)).Elements} (f : x ⟶ y) :
    (A.obj X).map f.hom (atIdentity L x) = atIdentity L y := by
  have e := L.natural (X := X) (I := x.obj) (𝟙 X, x.val.1) x.val.2.down (𝟙 X) f.hom
  have he := move_pair (Γ := Γ) (X := X) (I := x.obj) (𝟙 X, x.val.1) (𝟙 X) f.hom
  rw [Category.id_comp] at he
  rw [he] at e
  unfold move at e
  rw [A.map_id] at e
  have he : (⟨Γ.map f.hom x.val.1, ⟨Cube.comp f.hom.unop x.val.2.down⟩⟩ :
      (total (interval Γ)).obj y.obj) = y.val := f.map_val
  exact e.trans (congrArg (fun z : (total (interval Γ)).obj y.obj =>
    L.val (X := X) (I := y.obj) (𝟙 X, z.1) z.2.down) he)

def solution (hF : F.Lawful) : Term (reindex (fiberAt π X) p) where
  val x := ⟨atIdentity (F.fill (box p b)) x,
    (F.fill_over (box p b) hF (X := X) (I := x.obj) (𝟙 X, x.val.1) x.val.2.down).trans
      (send_id (p.app x.obj x.val))⟩
  property f := Subtype.ext (atIdentity_natural (F.fill (box p b)) f)

theorem solution_fills (hF : F.Lawful) : b.Fills (solution p b F hF) := by
  constructor
  · apply Term.ext
    intro x
    apply Subtype.ext
    have e := F.fill_start (box p b) hF
    exact (congrArg (fun a : parameter X Γ ⟶ A =>
      atLabel a (X := X) (I := x.obj) (𝟙 X, x.val)) e).trans (send_id (b.base.val x).val)
  · intro x h
    apply Subtype.ext
    exact (F.fill_tube (box p b) hF (X := X) (I := x.obj) (𝟙 X, x.val.1) h x.val.2.down).trans
      (send_id (b.tube.val x h).val)

def native (X : Siteᵒᵖ) (hF : F.Lawful) : Filling (fiberAt π X) where
  fill p _ b := solution p b F hF

theorem native_lawful (X : Siteᵒᵖ) (hF : F.Lawful) : (native F X hF).Lawful where
  fills p _ b := solution_fills p b F hF
  uniform p φ b σ := by
    apply Term.ext
    intro x
    apply Subtype.ext
    have e := F.fill_uniform (box p b) hF (change X σ)
    exact congrArg (fun L => atIdentity L x) e.symm

def along (Γ : Context.{u}) (f : X ⟶ Y) : parameter Y Γ ⟶ parameter X Γ :=
  transformation (P := parameter Y Γ) (W := parameter X Γ) (fun x => (f ≫ x.1, x.2))
    (fun x g k => by
      refine (move_pair (X := X) (Γ := Γ) _ g k).trans ?_
      rw [move_pair]
      exact Prod.ext (Category.assoc _ _ _) rfl)

theorem send_send {a : Value W X I} (f : X ⟶ Y) (g : Y ⟶ Z) :
    send g (send f a) = send (f ≫ g) a := by
  unfold send
  rw [W.map_comp]
  rfl

def fiberMap (π : A ⟶ W) (f : X ⟶ Y) :
    fiberAt π X ⟶ reindex (fiberAt π Y) (W.map f) where
  app _ := TypeCat.ofHom fun a => ⟨send f a.val, send_over f a.property⟩
  naturality x y m := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact NatTrans.naturality_apply (A.map f) m.hom a.val

def extend (f : X ⟶ Y) : OpenBox (reindex (fiberAt π Y) (p ≫ W.map f)) φ :=
  b.map (Functor.whiskerLeft p.mapElements (fiberMap π f))

theorem line_along (f : X ⟶ Y) :
    line (p ≫ W.map f) = (line p).reindex (along Γ f) := by
  unfold line Line.reindex
  congr 1
  funext Z I x r
  exact send_send f x.1

theorem cap_along (f : X ⟶ Y) :
    cap _ (extend p b f) = along Γ f ≫ cap p b := by
  apply NatTrans.ext
  funext Z
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact send_send f x.1

theorem fill_congr {P : Ordinary.{u}} {L K : Line P W} {ψ χ : Extent P}
    (c : Box π L ψ) (d : Box π K χ) (e : L = K) (eφ : ψ = χ) (cap : c.cap = d.cap)
    (tube : ∀ {Z : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P Z I) (hx hy r),
      c.tube x hx r = d.tube x hy r) : F.fill c = F.fill d := by
  subst K χ
  rw [Box.ext c cap (fun x h => tube x h h)]

theorem fill_along (hF : F.Lawful) (f : X ⟶ Y) :
    F.fill (box _ (extend p b f)) = (F.fill (box p b)).reindex (along Γ f) := by
  rw [F.fill_uniform _ hF]
  apply fill_congr _ _ _ (line_along p f) rfl (cap_along p b f)
  intro Z I x h _ r
  exact send_send f x.1

theorem atIdentity_along (L : Line (parameter X Γ) A) (f : X ⟶ Y)
    (x : (total (interval Γ)).Elements) :
    send f (atIdentity L x) = atIdentity (L.reindex (along Γ f)) x := by
  have e := L.natural (X := X) (I := x.obj) (𝟙 X, x.val.1) x.val.2.down f (𝟙 x.obj)
  have he := move_pair (Γ := Γ) (X := X) (I := x.obj) (𝟙 X, x.val.1) f (𝟙 x.obj)
  rw [Category.id_comp, Γ.map_id] at he
  rw [he, show Cube.comp (𝟙 x.obj).unop x.val.2.down = x.val.2.down from
    @Category.id_comp Cube _ x.obj.unop ⟨1⟩ x.val.2.down] at e
  unfold move at e
  rw [(A.obj Y).map_id] at e
  change _ = L.val (X := Y) (I := x.obj) (f ≫ 𝟙 Y, x.val.1) x.val.2.down
  rw [Category.comp_id]
  exact e

theorem native_along (hF : F.Lawful) (f : X ⟶ Y) :
    Term.map (Functor.whiskerLeft p.mapElements (fiberMap π f)) ((native F X hF).fill p φ b) =
      (native F Y hF).fill (p ≫ W.map f) φ (extend p b f) := by
  apply Term.ext
  intro x
  apply Subtype.ext
  exact (atIdentity_along (F.fill (box p b)) f x).trans
    (congrArg (fun L => atIdentity L x) (fill_along p b F hF f).symm)

end StageBox

/-- Chosen native fillings whose results commute with every smooth arrow. -/
structure StageFilling (π : A ⟶ W) where
  op : ∀ X, Filling (fiberAt π X)
  lawful : ∀ X, (op X).Lawful
  along : ∀ {X Y : Siteᵒᵖ} {Γ : Context.{u}} (p : total (interval Γ) ⟶ W.obj X)
    {φ : Cofibration Γ} (b : OpenBox (reindex (fiberAt π X) p) φ) (f : X ⟶ Y),
    Term.map (Functor.whiskerLeft p.mapElements (StageBox.fiberMap π f)) ((op X).fill p φ b) =
      (op Y).fill (p ≫ W.map f) φ (StageBox.extend p b f)

variable {π : A ⟶ W}

def Composition.toStages (F : Composition π) (hF : F.Lawful) : StageFilling π where
  op X := StageBox.native F X hF
  lawful X := StageBox.native_lawful F X hF
  along {_ _ _} p {_} b f := StageBox.native_along p b F hF f

end SquareKit.Cubical.SmoothModes

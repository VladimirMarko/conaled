import SquareKit.Internal.Cubical.SmoothTreeLabels

/-! Composition and face-fixed transport over smooth parameters, following
Coquand, Huber and Mörtberg, Definition 3 and Lemma 4. A parameter is
an arbitrary smooth cubical presheaf. Uniformity includes smooth and
cubical substitution simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A P Q R W : Ordinary.{u}}
structure Line (P W : Ordinary.{u}) where
  val : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value P X I → Chain.Weight I → Value W X I
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I) (r : Chain.Weight I)
    (f : X ⟶ Y) (k : I ⟶ J), move (val x r) f k = val (move x f k) (Cube.comp k.unop r)

structure Extent (P : Ordinary.{u}) where
  val : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ}, Value P X I → Face.Carrier I.unop.dimension
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I)
    (f : X ⟶ Y) (k : I ⟶ J), Face.substitute k.unop (val x) = val (move x f k)

def Line.reindex (L : Line P W) (σ : Q ⟶ P) : Line Q W where
  val x r := L.val (atLabel σ x) r
  natural x r f k := by rw [L.natural, label_move]

def Extent.reindex (φ : Extent P) (σ : Q ⟶ P) : Extent Q where
  val x := φ.val (atLabel σ x)
  natural x f k := by rw [φ.natural, label_move]

def Line.atEnd (L : Line P W) (b : Bool) : P ⟶ W :=
  transformation (fun x => L.val x (Cube.endpoint _ b)) (by
    intros
    rw [L.natural, Cube.comp_endpoint])

def Extent.Full (φ : Extent P) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I), Face.Full (φ.val x)

def Line.Fixed (L : Line P W) (φ : Extent P) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I), Face.Full (φ.val x) →
    ∀ r, L.val x r = L.val x (Cube.endpoint _ false)

theorem Line.Fixed.reindex {L : Line P W} {φ : Extent P} (h : L.Fixed φ) (σ : Q ⟶ P) :
    (L.reindex σ).Fixed (φ.reindex σ) :=
  fun x => h (atLabel σ x)

structure Transport (π : A ⟶ W) where
  go : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P), L.Fixed φ →
    ∀ (a : P ⟶ A), a ≫ π = L.atEnd false → (P ⟶ A)

structure Transport.Lawful {π : A ⟶ W} (F : Transport π) : Prop where
  over : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P) (h a ha),
    F.go L φ h a ha ≫ π = L.atEnd true
  full : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P) (h a ha),
    φ.Full → F.go L φ h a ha = a
  uniform : ∀ {P Q : Ordinary.{u}} (L : Line P W) (φ : Extent P) (h a ha) (σ : Q ⟶ P),
    σ ≫ F.go L φ h a ha = F.go (L.reindex σ) (φ.reindex σ) (h.reindex σ)
      (σ ≫ a) (by rw [Category.assoc, ha]; rfl)

def Line.const (p : P ⟶ W) : Line P W where
  val x _ := atLabel p x
  natural x _ f k := (label_move p x f k).symm

structure Box (π : A ⟶ W) (L : Line P W) (φ : Extent P) where
  cap : P ⟶ A
  start : cap ≫ π = L.atEnd false
  tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I), Face.Full (φ.val x) →
    Chain.Weight I → Value A X I
  over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h r), atLabel π (tube x h r) = L.val x r
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I) (h r) (f : X ⟶ Y) (k : I ⟶ J) (h'),
    move (tube x h r) f k = tube (move x f k) h' (Cube.comp k.unop r)
  bottom : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h),
    tube x h (Cube.endpoint _ false) = atLabel cap x

variable {π : A ⟶ W} {L : Line P W} {φ : Extent P}

def Box.reindex (b : Box π L φ) (σ : Q ⟶ P) :
    Box π (L.reindex σ) (φ.reindex σ) where
  cap := σ ≫ b.cap
  start := by rw [Category.assoc, b.start]; rfl
  tube x := b.tube (atLabel σ x)
  over x := b.over (atLabel σ x)
  natural x h r f k h' := by
    change Face.Full (φ.val (atLabel σ (move x f k))) at h'
    revert h'
    rw [label_move]
    intro h'
    exact b.natural _ _ _ _ _ _
  bottom x := b.bottom (atLabel σ x)

structure Composition (π : A ⟶ W) where
  comp : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P), Box π L φ → (P ⟶ A)

structure Composition.Lawful (F : Composition π) : Prop where
  over : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P) (b : Box π L φ),
    F.comp L φ b ≫ π = L.atEnd true
  full : ∀ {P : Ordinary.{u}} (L : Line P W) (φ : Extent P) (b : Box π L φ)
    {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h : Face.Full (φ.val x)),
    atLabel (F.comp L φ b) x = b.tube x h (Cube.endpoint _ true)
  uniform : ∀ {P Q : Ordinary.{u}} (L : Line P W) (φ : Extent P) (b : Box π L φ) (σ : Q ⟶ P),
    σ ≫ F.comp L φ b = F.comp (L.reindex σ) (φ.reindex σ) (b.reindex σ)

def Box.constant (h : L.Fixed φ) {a : P ⟶ A} (ha : a ≫ π = L.atEnd false) :
    Box π L φ where
  cap := a
  start := ha
  tube x _ _ := atLabel a x
  over {_ _} x hx r := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app ha _) _) x).trans (h x hx r).symm
  natural x _ _ f k _ := (label_move a x f k).symm
  bottom _ _ := rfl

def Composition.transport (F : Composition π) : Transport π where
  go L φ h _ ha := F.comp L φ (Box.constant h ha)

theorem Composition.transport_lawful {F : Composition π} (hF : F.Lawful) :
    F.transport.Lawful where
  over _ _ _ _ _ := hF.over _ _ _
  full L φ h a ha hf := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact hF.full L φ (Box.constant h ha) x (hf x)
  uniform L φ h a ha σ := hF.uniform L φ (Box.constant h ha) σ

end SquareKit.Cubical.SmoothModes

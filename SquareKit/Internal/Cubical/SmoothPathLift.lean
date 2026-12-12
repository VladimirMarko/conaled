import SquareKit.Internal.Cubical.SmoothPathStart
import SquareKit.Internal.Cubical.SmoothBackwards

/-! Lift a line backwards and adjust its start along two lines
that are stationary on the specified parameters. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {P Q A W : Ordinary.{u}} {π : A ⟶ W}

def Extent.empty (P : Ordinary.{u}) : Extent P where
  val _ := Face.bot _
  natural _ _ _ := rfl

theorem Line.Above.atEnd {K : Line P A} {L : Line P W} (e : K.Above π L) (b : Bool) :
    K.atEnd b ≫ π = L.atEnd b := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact e x _

namespace Composition
variable (F : Composition π) {a : P ⟶ A} {L : Line P W}

def emptyBox (h : a ≫ π = L.atEnd false) : Box π L (Extent.empty P) :=
  Box.constant (fun _ hx => False.elim (Bool.false_ne_true hx)) h

def followLine (L : Line P W) (a : P ⟶ A) (h : a ≫ π = L.atEnd false) : Line P A :=
  F.fill (emptyBox h)

theorem followLine_over (hF : F.Lawful) (h : a ≫ π = L.atEnd false) :
    (F.followLine L a h).Above π L :=
  fun x r => F.fill_over _ hF x r

theorem followLine_start (hF : F.Lawful) (h : a ≫ π = L.atEnd false) :
    (F.followLine L a h).atEnd false = a := F.fill_start (emptyBox h) hF

def emptyEndBox (h : a ≫ π = L.atEnd true) : EndBox π L (Extent.empty P) where
  cap := a
  start := h
  tube x _ _ := atLabel a x
  over _ hx _ := False.elim (Bool.false_ne_true hx)
  natural x _ _ f k _ := (label_move a x f k).symm
  top _ _ := rfl

def returnLine (L : Line P W) (a : P ⟶ A) (h : a ≫ π = L.atEnd true) : Line P A :=
  F.backwards (emptyEndBox h)

theorem returnLine_over (hF : F.Lawful) (h : a ≫ π = L.atEnd true) :
    (F.returnLine L a h).Above π L :=
  fun x r => F.backwards_over _ hF x r

theorem returnLine_start (hF : F.Lawful) (h : a ≫ π = L.atEnd true) :
    (F.returnLine L a h).atEnd true = a := F.backwards_start _ hF

end Composition

/-- Two legs from the initial endpoint of L, stationary after restricting
along i. The tail of L is the given sample. -/
structure PathAdjustment (i : Q ⟶ P) (L : Line P W) where
  first : Line P W
  second : Line P W
  begin_at : first.atEnd false = L.atEnd false
  middle : second.atEnd false = first.atEnd true
  fixed_first : first.reindex i = Line.const ((L.reindex i).atEnd false)
  fixed_second : second.reindex i = Line.const ((L.reindex i).atEnd false)

namespace PathAdjustment
variable {i : Q ⟶ P} {L : Line P W} {a : P ⟶ A} (D : PathAdjustment i L)
  {F : Composition π} (hF : F.Lawful) (ha : a ≫ π = L.atEnd true)

def firstLift (D : PathAdjustment i L) (hF : F.Lawful) (ha : a ≫ π = L.atEnd true) : Line P A :=
  F.followLine D.first ((F.returnLine L a ha).atEnd false)
    ((Line.Above.atEnd (F.returnLine_over hF ha) false).trans D.begin_at.symm)

theorem firstLift_over (D : PathAdjustment i L) (hF : F.Lawful) (ha : a ≫ π = L.atEnd true) :
    (D.firstLift hF ha).Above π D.first := F.followLine_over hF _

def secondLift (D : PathAdjustment i L) (hF : F.Lawful) (ha : a ≫ π = L.atEnd true) : Line P A :=
  F.followLine D.second ((D.firstLift hF ha).atEnd true)
    ((Line.Above.atEnd (D.firstLift_over hF ha) true).trans D.middle.symm)

theorem secondLift_over (D : PathAdjustment i L) (hF : F.Lawful) (ha : a ≫ π = L.atEnd true) :
    (D.secondLift hF ha).Above π D.second := F.followLine_over hF _

/-- Alter the initial point of a lift by a vertical path. -/
theorem advance {G : HomogeneousOp π} {p q : Q ⟶ A} (hF : G.Lawful) {H : Line Q A} {R : Line Q W}
    (v : H.Above π (Line.const (R.atEnd false)))
    (e : H.atEnd false = p)
    (w : ∃ K : Line Q A, K.Above π R ∧ K.atEnd false = p ∧ K.atEnd true = q) :
    ∃ K : Line Q A, K.Above π R ∧ K.atEnd false = H.atEnd true ∧ K.atEnd true = q := by
  obtain ⟨K, hK, h0, h1⟩ := w
  have s := e.trans h0.symm
  exact ⟨_, PathStart.above K H hK v s hF, PathStart.zero K H hK v s hF,
    (PathStart.one K H hK v s hF).trans h1⟩

theorem lift (D : PathAdjustment i L) (hF : F.Lawful) (ha : a ≫ π = L.atEnd true) :
    ∃ (b : P ⟶ A) (K : Line Q A), b ≫ π = D.second.atEnd true ∧ K.Above π (L.reindex i) ∧
      K.atEnd false = i ≫ b ∧ K.atEnd true = i ≫ a := by
  refine ⟨(D.secondLift hF ha).atEnd true, ?_⟩
  have e := Line.Above.atEnd (D.secondLift_over hF ha) true
  have v : ((D.secondLift hF ha).reindex i).Above π (Line.const ((L.reindex i).atEnd false)) := by
    rw [← D.fixed_second]
    exact fun x r => D.secondLift_over hF ha (atLabel i x) r
  have u : ((D.firstLift hF ha).reindex i).Above π (Line.const ((L.reindex i).atEnd false)) := by
    rw [← D.fixed_first]
    exact fun x r => D.firstLift_over hF ha (atLabel i x) r
  have e₁ : (D.firstLift hF ha).atEnd false = (F.returnLine L a ha).atEnd false :=
    F.followLine_start hF _
  have e₂ : (D.secondLift hF ha).atEnd false = (D.firstLift hF ha).atEnd true :=
    F.followLine_start hF _
  have h : ∃ K : Line Q A, K.Above π (L.reindex i) ∧
      K.atEnd false = i ≫ (F.returnLine L a ha).atEnd false ∧ K.atEnd true = i ≫ a :=
    ⟨(F.returnLine L a ha).reindex i, fun x r => F.returnLine_over hF ha (atLabel i x) r,
      rfl, congrArg (i ≫ ·) (F.returnLine_start hF ha)⟩
  obtain ⟨K,hK,s,t⟩ := advance (Composition.homogeneous_lawful hF) v (congrArg (i ≫ ·) e₂)
    (advance (Composition.homogeneous_lawful hF) u (congrArg (i ≫ ·) e₁) h)
  exact ⟨K,e,hK,s,t⟩

end PathAdjustment
end SquareKit.Cubical.SmoothModes

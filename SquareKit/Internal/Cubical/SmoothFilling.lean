import SquareKit.Internal.Cubical.SmoothTreeCompose
import SquareKit.Internal.Cubical.IntervalLeftUnit

/-! Cut a line at each coordinate and add the zero face with the original
cap. This extends the chosen composition and computes at both ends. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W P Q : Ordinary.{u}}

def Line.cut (L : Line P W) (r : Coordinate P) : Line P W where
  val x s := L.val x (Cube.meet (r.val x) s)
  natural x s f k := by rw [L.natural, Cube.comp_meet, r.natural]

theorem Line.cut_start (L : Line P W) (r : Coordinate P) :
    (L.cut r).atEnd false = L.atEnd false := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (L.val x) (Cube.meet_zero _)

theorem Line.cut_finish (L : Line P W) (r : Coordinate P) :
    (L.cut r).atEnd true = L.eval r := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (L.val x) (Cube.meet_one _)

def Extent.join (φ ψ : Extent P) : Extent P where
  val x := Face.join (φ.val x) (ψ.val x)
  natural x f k := by rw [Face.substitute_join, φ.natural, ψ.natural]

namespace Box
variable {π : A ⟶ W} {L : Line P W} {φ : Extent P} (b : Box π L φ) (r : Coordinate P)
theorem ext {c : Box π L φ} (cap : b.cap = c.cap)
    (tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (hx r), b.tube x hx r = c.tube x hx r) :
    b = c := by
  cases b
  cases c
  congr 1
  funext X I x hx s
  exact tube x hx s

open Classical in
def cutSide (x : Value P X I) (s : Chain.Weight I) : Value A X I :=
  if h : Face.Full (φ.val x) then b.tube x h (Cube.meet (r.val x) s) else atLabel b.cap x

theorem cutSide_full (x : Value P X I) (h : Face.Full (φ.val x)) (s : Chain.Weight I) :
    b.cutSide r x s = b.tube x h (Cube.meet (r.val x) s) := by
  unfold cutSide
  rw [dite_eq_left h]

theorem cutSide_zero (x : Value P X I) (s : Chain.Weight I)
    (e : Cube.meet (r.val x) s = Cube.endpoint _ false) : b.cutSide r x s = atLabel b.cap x := by
  unfold cutSide
  split
  · rw [e, b.bottom]
  · rfl

theorem cutSide_fixed (x : Value P X I)
    (h : Face.Full ((φ.join (r.wall false)).val x)) (n : ¬ Face.Full (φ.val x)) :
    r.val x = Cube.endpoint _ false :=
  (Face.full_endpoint_iff _ _).mp ((Face.full_join _ _).mp h |>.resolve_left n)

def cut : Box π (L.cut r) (φ.join (r.wall false)) where
  cap := b.cap
  start := b.start.trans (L.cut_start r).symm
  tube x _ s := b.cutSide r x s
  bottom x _ := b.cutSide_zero r x _ (Cube.meet_zero _)
  over x h s := by
    by_cases hx : Face.Full (φ.val x)
    · rw [b.cutSide_full r x hx, b.over]
      rfl
    have e : Cube.meet (r.val x) s = Cube.endpoint _ false := by
      rw [cutSide_fixed r x h hx, Cube.zero_meet]
    rw [b.cutSide_zero r x s e]
    exact (congrArg (fun q : P ⟶ W => atLabel q x) b.start).trans (congrArg (L.val x) e.symm)
  natural x h s f k _ := by
    by_cases hx : Face.Full (φ.val x)
    · have hy : Face.Full (φ.val (move x f k)) := by
        rw [← φ.natural]; exact Face.full_substitute _ _ hx
      rw [b.cutSide_full r x hx, b.cutSide_full r _ hy, b.natural _ hx _ f k hy,
        Cube.comp_meet, r.natural]
    have e := cutSide_fixed r x h hx
    rw [b.cutSide_zero r x s (by rw [e, Cube.zero_meet]),
      b.cutSide_zero r (move x f k) _ (by
        rw [← r.natural, e, Cube.comp_endpoint, Cube.zero_meet]), label_move]

theorem cut_reindex (σ : Q ⟶ P) :
    (b.cut r).reindex σ = (b.reindex σ).cut (r.reindex σ) := rfl
end Box

def Extent.top (P : Ordinary.{u}) : Extent P where
  val _ := Face.top _
  natural _ _ _ := Face.substitute_top _

variable {π : A ⟶ W} {L : Line P W} {φ : Extent P}
namespace Composition
open Box
variable (F : Composition π) (hF : F.Lawful) (b : Box π L φ)

def atCoord (r : Coordinate P) : P ⟶ A := F.comp _ _ (b.cut r)

theorem atCoord_over (hF : F.Lawful) (r : Coordinate P) :
    F.atCoord b r ≫ π = L.eval r := (hF.over _ _ _).trans (L.cut_finish r)

theorem atCoord_uniform (hF : F.Lawful) (r : Coordinate P) (σ : Q ⟶ P) :
    σ ≫ F.atCoord b r = F.atCoord (b.reindex σ) (r.reindex σ) :=
  hF.uniform _ _ _ _

theorem atCoord_full (hF : F.Lawful) (r : Coordinate P) (x : Value P X I) (h : Face.Full (φ.val x)) :
    atLabel (F.atCoord b r) x = b.tube x h (r.val x) := by
  have hx : Face.Full ((φ.join (r.wall false)).val x) := (Face.full_join _ _).mpr (.inl h)
  exact (hF.full _ _ (b.cut r) x hx).trans
    ((b.cutSide_full r x h _).trans (congrArg (b.tube x h) (Cube.meet_one _)))

theorem atCoord_zero (hF : F.Lawful) (r : Coordinate P) (x : Value P X I)
    (e : r.val x = Cube.endpoint _ false) : atLabel (F.atCoord b r) x = atLabel b.cap x := by
  have hx : Face.Full ((φ.join (r.wall false)).val x) :=
    (Face.full_join _ _).mpr (.inr ((Face.full_endpoint_iff _ _).mpr e))
  exact (hF.full _ _ (b.cut r) x hx).trans (b.cutSide_zero r x _ (by rw [e, Cube.zero_meet]))

/-- The entire line of values, recovered from one far-end operation. -/
def fill : Line P A where
  val {X I} x r := atLabel (F.atCoord (b.reindex (parameter (Extent.top P))) (axis _))
    (X := X) (I := I) ⟨x, rfl, r⟩
  natural {_ _ _ _} x r f k := by
    let t : Side (Extent.top P) _ _ := ⟨x, rfl, r⟩
    let a := F.atCoord (b.reindex (parameter (Extent.top P))) (axis _)
    exact (label_move a t f k).symm.trans (congrArg (atLabel a) (Side.move_eq t f k))

theorem fill_eval (hF : F.Lawful) (r : Coordinate P) :
    (F.fill b).eval r = F.atCoord b r :=
  atCoord_uniform F (b.reindex (parameter (Extent.top P))) hF (axis _)
    (sectionOn (Extent.top P) (𝟙 P) (fun _ => rfl) r)

theorem fill_over (hF : F.Lawful) (x : Value P X I) (r : Chain.Weight I) :
    atLabel π ((F.fill b).val x r) = L.val x r :=
  congrArg (fun a : sides (Extent.top P) ⟶ W => atLabel a (X := X) (I := I) ⟨x,rfl,r⟩)
    (atCoord_over F (b.reindex (parameter (Extent.top P))) hF (axis _))

theorem fill_tube (hF : F.Lawful) (x : Value P X I) (h : Face.Full (φ.val x)) (r : Chain.Weight I) :
    (F.fill b).val x r = b.tube x h r :=
  atCoord_full F (b.reindex (parameter (Extent.top P))) hF (axis _) (X := X) (I := I) ⟨x,rfl,r⟩ h

theorem fill_start (hF : F.Lawful) : (F.fill b).atEnd false = b.cap := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact atCoord_zero F (b.reindex (parameter (Extent.top P))) hF (axis _)
    (X := X) (I := I) ⟨x,rfl,Cube.endpoint _ false⟩ rfl

theorem fill_uniform (hF : F.Lawful) (σ : Q ⟶ P) :
    (F.fill b).reindex σ = F.fill (b.reindex σ) := by
  have e := atCoord_uniform F (b.reindex (parameter (Extent.top P))) hF (axis _)
    (sideChange (Extent.top P) σ)
  unfold fill Line.reindex
  congr 1
  funext X I x r
  exact congrArg (fun a : sides (Extent.top Q) ⟶ A =>
    atLabel a (X := X) (I := I) ⟨x,rfl,r⟩) e

theorem comp_congr {K : Line P W} {ψ : Extent P} {c : Box π K ψ}
    (e : L = K) (d : φ = ψ) (cap : b.cap = c.cap)
    (tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (hx hy r),
      b.tube x hx r = c.tube x hy r) : F.comp L φ b = F.comp K ψ c := by
  subst K ψ
  rw [Box.ext b cap (fun x h => tube x h h)]

theorem fill_finish (hF : F.Lawful) : (F.fill b).atEnd true = F.comp L φ b := by
  refine (fill_eval F b hF (.endpt P true)).trans ?_
  apply comp_congr
  · unfold Line.cut
    cases L
    congr 1
    funext X I x r
    simp only [Coordinate.endpt, Cube.one_meet]
  · unfold Extent.join
    cases φ
    congr 1
    funext X I x
    apply Face.Carrier.ext
    intro ρ
    change (_ || false) = _
    exact Bool.or_false _
  · rfl
  · intro X I x hx hy r
    refine (b.cutSide_full (.endpt P true) x hy r).trans ?_
    apply congrArg (b.tube x hy)
    exact Cube.one_meet r

end Composition

end SquareKit.Cubical.SmoothModes

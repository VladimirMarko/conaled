import SquareKit.Internal.Cubical.SmoothTreeRaise
import SquareKit.Internal.Cubical.SmoothTubeComposition
import SquareKit.Internal.Cubical.SmoothPullbackComposition

/-! A large parameter may not lower. Read at each of its elements
using the raised small representable. Uniformity recovers all choices. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u v
variable {A W P Q : Ordinary.{u}} {π : A ⟶ W}

def lowerMap (f : raise.{u,v}.obj P ⟶ raise.obj A) : P ⟶ A :=
  transformation (fun x => (atLabel f (ULift.up x)).down) (fun x g k =>
    congrArg ULift.down (label_move f (ULift.up x) g k).symm)

def Line.lower (L : Line (raise.{u,v}.obj P) (raise.obj W)) : Line P W where
  val x r := (L.val (ULift.up x) r).down
  natural x r g k := congrArg ULift.down (L.natural (ULift.up x) r g k)

def Extent.lower (φ : Extent (raise.{u,v}.obj P)) : Extent P where
  val x := φ.val (ULift.up x)
  natural x g k := φ.natural (ULift.up x) g k

def Box.lower {L : Line (raise.{u,v}.obj P) (raise.obj W)} {φ : Extent (raise.{u,v}.obj P)}
    (b : Box (raise.map π) L φ) : Box π L.lower φ.lower where
  cap := lowerMap b.cap
  start := congrArg lowerMap b.start
  tube x h r := (b.tube (ULift.up x) h r).down
  over x h r := congrArg ULift.down (b.over (ULift.up x) h r)
  natural x h r g k d := congrArg ULift.down (b.natural (ULift.up x) h r g k d)
  bottom x h := congrArg ULift.down (b.bottom (ULift.up x) h)

def Line.up (L : Line P W) : Line (raise.{u,v}.obj P) (raise.obj W) where
  val x r := ULift.up (L.val x.down r)
  natural x r g k := congrArg ULift.up (L.natural x.down r g k)

def Extent.up (φ : Extent P) : Extent (raise.{u,v}.obj P) where
  val x := φ.val x.down
  natural x g k := φ.natural x.down g k

def Box.up {L : Line P W} {φ : Extent P} (b : Box π L φ) :
    Box (raise.{u,v}.map π) L.up φ.up where
  cap := raise.map b.cap
  start := congrArg raise.{u,v}.map b.start
  tube x h r := ULift.up (b.tube x.down h r)
  over x h r := congrArg ULift.up (b.over x.down h r)
  natural x h r g k d := congrArg ULift.up (b.natural x.down h r g k d)
  bottom x h := congrArg ULift.up (b.bottom x.down h)

namespace Composition
def lower (G : Composition (raise.{u,v}.map π)) : Composition π where
  comp _ _ b := lowerMap (G.comp _ _ b.up)

theorem lower_lawful {G : Composition (raise.{u,v}.map π)} (hG : G.Lawful) : G.lower.Lawful where
  over _ _ b := congrArg lowerMap (hG.over _ _ b.up)
  full _ _ b := fun x h => congrArg ULift.down (hG.full _ _ b.up (ULift.up x) h)
  uniform _ _ b σ := congrArg lowerMap (hG.uniform _ _ b.up (raise.map σ))

open StageBox
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {T U : Ordinary.{max u v}}

def probeMap (x : Value T X I) : raise.{u,v}.obj (probe X I) ⟶ T :=
  transformation (P := raise.obj (probe X I)) (W := T)
    (fun z => move x z.down.1 z.down.2.down.op) (by
      intro Z V J K z f k
      change move (move x _ _) _ _ = move x (move z.down f k).1 (move z.down f k).2.down.op
      rw [move_move, move_probe]
      rfl)

theorem probeMap_origin (x : Value T X I) :
    atLabel (probeMap.{u,v} x) (X := X) (I := I) ⟨origin X I⟩ = x := move_id x

theorem probeMap_move (x : Value T X I) (f : X ⟶ Y) (k : I ⟶ J) :
    probeMap.{u,v} (move x f k) =
      raise.map (observe (M := probe.{u} X I) (X := Y) (I := J) (f,⟨k.unop⟩)) ≫ probeMap x := by
  apply NatTrans.ext
  funext Z
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro z
  let a : Value (probe.{u} X I) Y J := (f,⟨k.unop⟩)
  change move (move x f k) z.down.1 z.down.2.down.op =
    move x (move a z.down.1 z.down.2.down.op).1 (move a z.down.1 z.down.2.down.op).2.down.op
  rw [move_move, move_probe]
  rfl

theorem probeMap_post (x : Value T X I) (σ : T ⟶ U) :
    probeMap.{u,v} (atLabel σ x) = probeMap x ≫ σ := by
  apply NatTrans.ext
  funext Z
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro z
  exact (label_move σ x z.down.1 z.down.2.down.op).symm

variable {L : Line T (raise.{u,v}.obj W)} {φ : Extent T} (b : Box (raise.map π) L φ)
    {F : Composition π}

def onProbe (F : Composition π) (x : Value T X I) : Value (raise.{u,v}.obj A) X I :=
  ULift.up (atLabel (F.comp _ _ (b.reindex (probeMap x)).lower) (origin X I))

theorem onProbe_move (hF : F.Lawful) (x : Value T X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (onProbe b F x) f k = onProbe b F (move x f k) := by
  let m := observe (M := probe.{u} X I) (X := Y) (I := J) (f,⟨k.unop⟩)
  let c := (b.reindex (probeMap x)).lower
  have h : atLabel m (origin Y J) = move (origin X I) f k :=
    (observe_origin _).trans (move_origin f k).symm
  unfold onProbe
  rw [probeMap_move]
  exact congrArg ULift.up ((label_move (F.comp _ _ c) (origin X I) f k).symm.trans
    ((congrArg (atLabel (F.comp _ _ c)) h.symm).trans
      (congrArg (fun t => atLabel t (origin Y J)) (hF.uniform _ _ c m))))

def up (hF : F.Lawful) : Composition (raise.{u,v}.map π) where
  comp _ _ b := transformation (onProbe b F) (onProbe_move b hF)

theorem up_lawful (hF : F.Lawful) : (up.{u,v} hF).Lawful where
  over L φ b := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun t => ULift.up (atLabel t (origin X I)))
      (hF.over _ _ (b.reindex (probeMap x)).lower)).trans
      (congrArg (atLabel (L.atEnd true)) (probeMap_origin.{u,v} x))
  full L φ b := by
    intro X I x h
    have d : Face.Full (φ.val (atLabel (probeMap.{u,v} x) (X := X) (I := I) ⟨origin X I⟩)) := by
      rw [probeMap_origin]
      exact h
    refine (congrArg ULift.up (hF.full _ _ (b.reindex (probeMap x)).lower (origin X I) d)).trans ?_
    have eq {y z : Value _ X I} (e : y = z) (hy hz) :
        b.tube y hy (Cube.endpoint _ true) = b.tube z hz (Cube.endpoint _ true) := by subst z; rfl
    exact eq (probeMap_origin.{u,v} x) d h
  uniform L φ b σ := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    change onProbe b F (atLabel σ x) = onProbe (b.reindex σ) F x
    unfold onProbe
    rw [probeMap_post]
    rfl

theorem up_lower (hF : F.Lawful) : (up.{u,v} hF).lower = F := by
  apply Composition.ext
  intro P L φ b
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (congrArg (fun t => atLabel t (origin X I))
    (hF.uniform _ _ b (observe x))).symm.trans
    (congrArg (atLabel (F.comp _ _ b)) (observe_origin x))

theorem lower_up {G : Composition (raise.{u,v}.map π)} (hG : G.Lawful) :
    up (lower_lawful hG) = G := by
  apply Composition.ext
  intro P L φ b
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (congrArg (fun t : raise.{u,v}.obj (probe X I) ⟶ raise.obj A => atLabel t (X := X) (I := I) ⟨origin X I⟩)
    (hG.uniform _ _ b (probeMap.{u,v} x))).symm.trans
    (congrArg (atLabel (G.comp _ _ b)) (probeMap_origin.{u,v} x))

end Composition
end SquareKit.Cubical.SmoothModes

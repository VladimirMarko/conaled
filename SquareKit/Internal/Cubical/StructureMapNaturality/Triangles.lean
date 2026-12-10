import SquareKit.Internal.Cubical.HomotopyLevelTransport
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
import SquareKit.Internal.Cubical.NativeStructureCoherence
import SquareKit.Internal.Cubical.CartesianNativeStructureCoherence
import SquareKit.Internal.Cubical.CartesianPathMapCoherence

set_option autoImplicit false
set_option warningAsError true

namespace Examples.RestrictedGroupNerveComparison.RecoveryEvaluation
open CategoryTheory SquareKit.Cubical.Cartesian SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
theorem left (q : Term (StructureIdentity.Native.equivalences D s t)) :
    pathApp (homogeneousReindex (explicitLeftInverse D a s b t) (pair (𝟙 Γ) q)) =
      pathApp (explicitLeftInverseAt D a s b t q) := by
  apply Term.ext
  intro x
  rfl
theorem right (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :
    pathApp (homogeneousReindex (explicitRightInverse D a s b t) (pair (𝟙 Γ) p)) =
      pathApp (explicitRightInverseAt D a s b t p) := by
  apply Term.ext
  intro x
  rfl
end Examples.RestrictedGroupNerveComparison.RecoveryEvaluation

namespace SquareKit.Cubical.Cartesian.ChosenFiberTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (c : Contractible (Homotopy.fiber f (Term.map f b)))
abbrev z₀ := Homotopy.fiberIntro f (Term.map f b) a p
abbrev z₁ := Homotopy.fiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b))
abbrev π := FiberPathRectification.first f (Term.map f b)
noncomputable def fiberPath :=
  let F := Homotopy.fiberFilling FA hFA FB hFB f (Term.map f b)
  let hF := Homotopy.fiberFilling_lawful FA hFA FB hFB f (Term.map f b)
  homogeneousConcat F hF (homogeneousReverse F hF (c.pathTo (z₀ f p))) (c.pathTo (z₁ f (b := b)))
noncomputable def selected := homogeneousConcat FA hFA
  (homogeneousReverse FA hFA (homogeneousPathMap (π f (b := b)) (c.pathTo (z₀ f p))))
  (homogeneousPathMap (π f (b := b)) (c.pathTo (z₁ f (b := b))))
noncomputable def projectedComparison : Term (homogeneousPath (homogeneousPath A a b)
    (homogeneousPathMap (π f (b := b)) (fiberPath f FA hFA FB hFB p c))
    (selected f FA hFA p c)) := by
  let F := Homotopy.fiberFilling FA hFA FB hFB f (Term.map f b)
  let hF := Homotopy.fiberFilling_lawful FA hFA FB hFB f (Term.map f b)
  let p₀ := c.pathTo (z₀ f p)
  let p₁ := c.pathTo (z₁ f (b := b))
  let H := PathMapCoherence.concat F hF FA hFA (π f (b := b)) (homogeneousReverse F hF p₀) p₁
  let K := NativeWhiskering.right FA hFA (PathMapCoherence.reverse F hF FA hFA (π f (b := b)) p₀)
    (homogeneousPathMap (π f (b := b)) p₁)
  let FP := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) a b
  let hFP := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) a b
  exact homogeneousConcat FP hFP H K
theorem map_path (q : Term (homogeneousPath A a b)) :
    Term.map (homogeneousMap f a b) q = homogeneousPathMap f q := by
  apply pathApp_injective
  rfl
noncomputable def triangle : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
    (homogeneousPathMap f (selected f FA hFA p c)) p) := by
  let H := projectedComparison f FA hFA FB hFB p c
  let K := homogeneousPathMap (homogeneousMap f a b) H
  let K' := Term.map (PathMapCoherence.endpointIso (map_path f _) (map_path f _)).hom K
  let L := FiberPathRectification.comparison f p (fiberPath f FA hFA FB hFB p c) FB hFB
  let F := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f a) (Term.map f b)
  let hF := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f a) (Term.map f b)
  exact homogeneousConcat F hF (homogeneousReverse F hF K') L
end SquareKit.Cubical.Cartesian.ChosenFiberTriangle

namespace SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (h : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
abbrev σ := projection A
abbrev f' := Functor.whiskerLeft (σ (A := A)).mapElements f
abbrev g' := Functor.whiskerLeft (σ (A := A)).mapElements g
abbrev a := generic A
abbrev b := Term.map (f' (f := f)) (a (A := A))
abbrev q := homogeneousReindex h (pair (σ (A := A)) (b (f := f)))
abbrev c := (E.reindex (σ (A := A))).fiberAt (b (f := f))
theorem selected_eq :
    ChosenFiberTriangle.selected (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _) (q g h) (c E) =
      E.chosenLeftInverse FA hFA g h := by
  apply pathApp_injective
  rfl
noncomputable def triangle :=
  let T := ChosenFiberTriangle.triangle (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _)
    (FB.reindex (σ (A := A))) (hFB.reindex _) (q g h) (c E)
  Term.map (PathMapCoherence.endpointIso
    (congrArg (homogeneousPathMap (f' (f := f))) (selected_eq E FA hFA g h)) rfl).hom T
end SquareKit.Cubical.Cartesian.NativeChosenLeftTriangle

namespace SquareKit.Cubical.Cartesian.RestrictedSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
def squareInclusion (Γ : Presheaf.Context.{u}) :=
  intervalSub (intervalContextInclusion Γ) ≫ intervalContextInclusion (Presheaf.total (Presheaf.interval Γ))
def ofOriginal (z : Presheaf.Term (Presheaf.reindex A
    (Presheaf.projection (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) ≫ Presheaf.projection (Presheaf.interval Γ)))) :
    Term (reindex (restrictFamily A) (NativeSquare.squareBase (restrict Γ))) :=
  Term.reindex (restrictTerm z) (squareInclusion Γ)
def line (z : Presheaf.Term (Presheaf.reindex A (Presheaf.projection (Presheaf.interval Γ)))) :
    Term (intervalCoefficient (restrictFamily A)) :=
  Term.reindex (restrictTerm z) (intervalContextInclusion Γ)
theorem path {a b : Presheaf.Term A} (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) :
    line (Presheaf.pathApp p) = pathApp (homogeneousTerm p) := by
  apply Term.ext
  intro x
  rfl
variable (z : Presheaf.Term (Presheaf.reindex A
    (Presheaf.projection (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) ≫ Presheaf.projection (Presheaf.interval Γ))))
theorem horizontal (ε : Bool) :
    Term.reindex (ofOriginal z) (endpointSub (total (interval (restrict Γ))) ε) =
    line (z.reindex (Presheaf.endpointSub (Presheaf.total (Presheaf.interval Γ)) ε)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change z.val ((Presheaf.total (Presheaf.interval (Presheaf.total (Presheaf.interval Γ)))).elementsMk (inclusion.op.obj I) ⟨⟨γ, ⟨inclusion.map r.down⟩⟩, ⟨inclusion.map (Cube.endpoint I.unop ε)⟩⟩) = _
  rw [inclusion_endpoint]
  rfl
theorem vertical (ε : Bool) :
    Term.reindex (ofOriginal z) (intervalSub (endpointSub (restrict Γ) ε)) =
    line (z.reindex (Presheaf.liftSub (Presheaf.interval (Presheaf.total (Presheaf.interval Γ))) (Presheaf.endpointSub Γ ε))) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change z.val ((Presheaf.total (Presheaf.interval (Presheaf.total (Presheaf.interval Γ)))).elementsMk (inclusion.op.obj I) ⟨⟨γ, ⟨inclusion.map (Cube.endpoint I.unop ε)⟩⟩, ⟨inclusion.map r.down⟩⟩) = _
  rw [inclusion_endpoint]
  rfl
end SquareKit.Cubical.Cartesian.RestrictedSquare
namespace SquareKit.Cubical.Cartesian.RestrictedConcatSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    (F : Presheaf.Filling A) (hF : F.Lawful) {a b c : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) (q : Presheaf.Term (Presheaf.homogeneousPath A b c))
noncomputable def square := Term.reindex (RestrictedSquare.ofOriginal (Presheaf.NativeConcat.square F hF p q))
  (swapIntervals (restrict Γ))
theorem left : Term.reindex (square F hF p q) (intervalSub (endpointSub (restrict Γ) false)) =
    Term.reindex (restrictTerm a) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.horizontal (Presheaf.NativeConcat.square F hF p q) false).trans
    (congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_left F hF p q))
theorem right : Term.reindex (square F hF p q) (intervalSub (endpointSub (restrict Γ) true)) =
    pathApp (homogeneousTerm q) :=
  (RestrictedSquare.horizontal (Presheaf.NativeConcat.square F hF p q) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_right F hF p q)).trans (RestrictedSquare.path q))
theorem bottom : Term.reindex (square F hF p q) (endpointSub (total (interval (restrict Γ))) false) =
    pathApp (homogeneousTerm p) :=
  (RestrictedSquare.vertical (Presheaf.NativeConcat.square F hF p q) false).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_zero F hF p q)).trans (RestrictedSquare.path p))
theorem top : Term.reindex (square F hF p q) (endpointSub (total (interval (restrict Γ))) true) =
    pathApp (homogeneousTerm (Presheaf.homogeneousConcat F hF p q)) :=
  (RestrictedSquare.vertical (Presheaf.NativeConcat.square F hF p q) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.NativeConcat.square_one F hF p q)).trans
      (RestrictedSquare.path (Presheaf.homogeneousConcat F hF p q)))
end SquareKit.Cubical.Cartesian.RestrictedConcatSquare

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (r : Term (homogeneousPath A a c)) (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = Term.reindex a (projection (interval Γ)))
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = pathApp q)
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = pathApp r)
noncomputable def concatSquare : Term (homogeneousPath (homogeneousPath A a c) r (homogeneousConcat F hF p q)) := by
  let l := Term.reindex a (projection (interval Γ))
  let h := (pathApp_one p).trans (pathApp_zero q).symm
  let z' := NativeSquare.fill F false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hl' := NativeSquare.fill_left F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hr' := NativeSquare.fill_right F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  have hb' := NativeSquare.fill_source F hF false l (pathApp q) (pathApp p) (pathApp_zero p) h
  let H := outputs l (pathApp q) z hl hr z' hl' hr' false (hb.trans hb'.symm) F hF
  let j := PathMapCoherence.endpointIso (show Term.reindex l (endpointSub Γ true) = a from rfl) (pathApp_one q)
  have h₀ : Term.map j.hom (output l (pathApp q) z hl hr true) = r := by
    apply pathApp_injective
    exact ht
  have h₁ : Term.map j.hom (output l (pathApp q) z' hl' hr' true) = homogeneousConcat F hF p q := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Cartesian.SquareOutputComparison
namespace SquareKit.Cubical.Cartesian.RestrictedConcatSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ}
    (F : Presheaf.Filling A) (hF : F.Lawful) {a b c : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b)) (q : Presheaf.Term (Presheaf.homogeneousPath A b c))
    {B : Family (restrict Γ)} (k : restrictFamily A ⟶ B) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def comparison :=
  SquareOutputComparison.concatSquare FB hFB (homogeneousPathMap k (homogeneousTerm p))
    (homogeneousPathMap k (homogeneousTerm q))
    (homogeneousPathMap k (homogeneousTerm (Presheaf.homogeneousConcat F hF p q)))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase (restrict Γ)).mapElements k) (square F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (left F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (right F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (bottom F hF p q))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (top F hF p q))
end SquareKit.Cubical.Cartesian.RestrictedConcatSquare

namespace SquareKit.Cubical
open CategoryTheory
universe u
theorem Cube.one_meet {I : Cube} (r : Cube.Hom I ⟨1⟩) :
    Cube.meet (Cube.endpoint I true) r = r := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => (Expr.Conv.meet_comm _ _).trans (.meet_one (r i)))
namespace Presheaf.OriginalReverseSquare
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := reverseInterval (total (interval Γ)) ≫ scaleInterval Γ ≫ reverseInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) =
    pathApp (Term.map (NativePathSingleton.reverseIso a b).hom p) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet r.down
    (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  rfl
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet r.down
    (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.endpoint I.unop false)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.zero_meet, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.endpoint I.unop true)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.one_meet]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
end Presheaf.OriginalReverseSquare
end SquareKit.Cubical

namespace SquareKit.Cubical.Cartesian.SquareOutputComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p : Term (homogeneousPath A a b)) (r : Term (homogeneousPath A b a))
    (z : Term (reindex A (NativeSquare.squareBase Γ)))
    (hl : Term.reindex z (intervalSub (endpointSub Γ false)) = Term.reindex b (projection (interval Γ)))
    (hr : Term.reindex z (intervalSub (endpointSub Γ true)) = pathApp p)
    (ht : Term.reindex z (endpointSub (total (interval Γ)) true) = Term.reindex b (projection (interval Γ)))
    (hb : Term.reindex z (endpointSub (total (interval Γ)) false) = pathApp r)
noncomputable def reverseSquare : Term (homogeneousPath (homogeneousPath A b a) r (homogeneousReverse F hF p)) := by
  let l := Term.reindex b (projection (interval Γ))
  let h := (pathApp_one p).symm
  let z' := NativeSquare.fill F true l (pathApp p) l rfl h
  have hl' := NativeSquare.fill_left F hF true l (pathApp p) l rfl h
  have hr' := NativeSquare.fill_right F hF true l (pathApp p) l rfl h
  have ht' := NativeSquare.fill_source F hF true l (pathApp p) l rfl h
  let H := outputs l (pathApp p) z hl hr z' hl' hr' true (ht.trans ht'.symm) F hF
  let j := PathMapCoherence.endpointIso (show Term.reindex l (endpointSub Γ false) = b from rfl) (pathApp_zero p)
  have h₀ : Term.map j.hom (output l (pathApp p) z hl hr false) = r := by
    apply pathApp_injective
    exact hb
  have h₁ : Term.map j.hom (output l (pathApp p) z' hl' hr' false) = homogeneousReverse F hF p := by
    apply pathApp_injective
    rfl
  exact Term.map (PathMapCoherence.endpointIso h₀ h₁).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Cartesian.SquareOutputComparison
namespace SquareKit.Cubical.Cartesian.RestrictedReverseSquare
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {A : Presheaf.Family Γ} {a b : Presheaf.Term A}
    (p : Presheaf.Term (Presheaf.homogeneousPath A a b))
def square := RestrictedSquare.ofOriginal (Presheaf.OriginalReverseSquare.square p)
theorem left : Term.reindex (square p) (intervalSub (endpointSub (restrict Γ) false)) =
    Term.reindex (restrictTerm b) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.vertical (Presheaf.OriginalReverseSquare.square p) false).trans
    (congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.left p))
theorem right : Term.reindex (square p) (intervalSub (endpointSub (restrict Γ) true)) =
    pathApp (homogeneousTerm p) :=
  (RestrictedSquare.vertical (Presheaf.OriginalReverseSquare.square p) true).trans
    ((congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.right p)).trans (RestrictedSquare.path p))
theorem top : Term.reindex (square p) (endpointSub (total (interval (restrict Γ))) true) =
    Term.reindex (restrictTerm b) (projection (interval (restrict Γ))) :=
  (RestrictedSquare.horizontal (Presheaf.OriginalReverseSquare.square p) true).trans
    (congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.top p))
theorem bottom : Term.reindex (square p) (endpointSub (total (interval (restrict Γ))) false) =
    pathApp (homogeneousTerm (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)) :=
  (RestrictedSquare.horizontal (Presheaf.OriginalReverseSquare.square p) false).trans
    ((congrArg RestrictedSquare.line (Presheaf.OriginalReverseSquare.bottom p)).trans
      (RestrictedSquare.path (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)))
variable {B : Family (restrict Γ)} (k : restrictFamily A ⟶ B) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def comparison :=
  SquareOutputComparison.reverseSquare FB hFB (homogeneousPathMap k (homogeneousTerm p))
    (homogeneousPathMap k (homogeneousTerm (Presheaf.Term.map (Presheaf.NativePathSingleton.reverseIso a b).hom p)))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase (restrict Γ)).mapElements k) (square p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (left p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (right p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (top p))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval (restrict Γ))).mapElements k)) (bottom p))
end SquareKit.Cubical.Cartesian.RestrictedReverseSquare

namespace SquareKit.Cubical.Presheaf.DependentLineEndpoint
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (F : Filling A) (hF : F.Lawful) (l r : Term A)
    (b : Term (reindex A (endpointSub Γ true)))
    (hl : l.reindex (endpointSub Γ true) = b) (hr : r.reindex (endpointSub Γ true) = b)
noncomputable def backward : Term (homogeneousPath (reindex A (endpointSub Γ false))
    (l.reindex (endpointSub Γ false)) (r.reindex (endpointSub Γ false))) := by
  let P := homogeneousPath A l r
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) l r
  let e₁ := pathReindexIso (reindex A (projection (interval (total (interval Γ))))) l r (endpointSub Γ true)
  let e₀ := pathReindexIso (reindex A (projection (interval (total (interval Γ))))) l r (endpointSub Γ false)
  let q := Term.map (eqToHom (congrArg₂ (homogeneousPath (reindex A (endpointSub Γ true))) hl hr).symm) (homogeneousRefl b)
  let q' := Term.map e₁.inv q
  let tube : PartialSection P ((Cofibration.bot Γ).reindex (projection (interval Γ))) :=
    { val := fun _ h => (Bool.false_ne_true h).elim
      property := fun _ h => (Bool.false_ne_true h).elim }
  let s := IntervalTransport.backwardRelative FP (Cofibration.bot Γ) tube q' (fun _ h => (Bool.false_ne_true h).elim)
  exact Term.map e₀.hom (s.reindex (endpointSub Γ false))
end SquareKit.Cubical.Presheaf.DependentLineEndpoint

namespace SquareKit.Cubical
open CategoryTheory
universe u
namespace Presheaf.OriginalMaxSquare
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := liftSub (interval (total (interval Γ))) (reverseInterval Γ) ≫ reverseInterval (total (interval Γ)) ≫ scaleInterval Γ ≫ reverseInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp r.down Cube.reversal)
    (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp r.down Cube.reversal)
    (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.one_meet]
  exact congrArg (fun t : Cube.Hom I.unop ⟨1⟩ => (show A.obj (Γ.elementsMk I γ) from (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) (show (interval Γ).obj (Γ.elementsMk I γ) from ULift.up t)))
    ((@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r.down Cube.reversal Cube.reversal).trans
      ((congrArg (Cube.comp r.down) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r.down)))
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.comp (Cube.meet (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)
    (Cube.comp r.down Cube.reversal)) Cube.reversal⟩ = _
  erw [Cube.endpoint_reversal, Cube.zero_meet, Cube.endpoint_reversal]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).2
end Presheaf.OriginalMaxSquare
end SquareKit.Cubical

namespace SquareKit.Cubical.Presheaf.OriginalSquareRectification
open CategoryTheory
universe u
def endpointIso {Ξ : Context.{u}} {A : Family Ξ} {a b c d : Term A}
    (h : a = c) (k : b = d) : homogeneousPath A a b ≅ homogeneousPath A c d where
  hom := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h),
       (p.property f).2.trans (congrArg (fun t => t.val y) k)⟩⟩)
    naturality := fun _ _ _ => rfl }
  inv := {
    app := fun _ => TypeCat.ofHom (fun p => ⟨p.val, fun {y} f =>
      ⟨(p.property f).1.trans (congrArg (fun t => t.val y) h.symm),
       (p.property f).2.trans (congrArg (fun t => t.val y) k.symm)⟩⟩)
    naturality := fun _ _ _ => rfl }
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (p q : Term (homogeneousPath A a b))
    (z : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (hb : z.reindex (endpointSub (total (interval Γ)) false) = pathApp p)
    (ht : z.reindex (endpointSub (total (interval Γ)) true) = b.reindex (projection (interval Γ)))
    (hl : z.reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp q)
    (hr : z.reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = b.reindex (projection (interval Γ)))
noncomputable def comparison : Term (homogeneousPath (homogeneousPath A a b) p q) := by
  let l := pathApp q
  let r := b.reindex (projection (interval Γ))
  let L := homogeneousPath (reindex A (projection (interval Γ))) l r
  let s : Term L := pathLam (z.reindex (swapIntervals Γ)) hl hr
  let s' : Term L := pathLam ((OriginalMaxSquare.square q).reindex (swapIntervals Γ))
    (OriginalMaxSquare.left q) (OriginalMaxSquare.right q)
  let e₁ := pathReindexIso (reindex (reindex A (projection (interval Γ))) (projection (interval (total (interval Γ))))) l r (endpointSub Γ true)
  let e₀ := pathReindexIso (reindex (reindex A (projection (interval Γ))) (projection (interval (total (interval Γ))))) l r (endpointSub Γ false)
  have he : s.reindex (endpointSub Γ true) = s'.reindex (endpointSub Γ true) := by
    apply Term.map_injective_of_iso e₁
    apply pathApp_injective
    exact ht.trans (OriginalMaxSquare.top q).symm
  let FL := pathFilling (F.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (hF.reindex _) l r
  let hFL := pathFilling_lawful (F.reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (hF.reindex _) l r
  let H := DependentLineEndpoint.backward FL hFL s s' (s.reindex (endpointSub Γ true)) rfl he.symm
  let j := e₀ ≪≫ endpointIso (pathApp_zero q) (show r.reindex (endpointSub Γ false) = b from rfl)
  have hp : Term.map j.hom (s.reindex (endpointSub Γ false)) = p := by
    apply pathApp_injective
    exact hb
  have hq : Term.map j.hom (s'.reindex (endpointSub Γ false)) = q := by
    apply pathApp_injective
    exact OriginalMaxSquare.bottom q
  exact Term.map (endpointIso hp hq).hom (homogeneousPathMap j.hom H)
end SquareKit.Cubical.Presheaf.OriginalSquareRectification

namespace SquareKit.Cubical.Presheaf.OriginalFiberRectification
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
def first (b : Term B) : homotopyFiber f b ⟶ A where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl
def pathOver {Δ : Context.{u}} (b : Term B) (σ : Δ ⟶ Γ) (z : Term (reindex (homotopyFiber f b) σ)) :=
  Term.map (pathReindexIso (reindex (reindex B (projection A)) (projection (interval (total A))))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (b.reindex (projection A)) (pair σ (sigmaFst (B := reindex (homogeneousPath (reindex B (projection A)) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (b.reindex (projection A))) (liftSub A σ)) z))).hom (sigmaSnd (B := reindex (homogeneousPath (reindex B (projection A)) (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (b.reindex (projection A))) (liftSub A σ)) z)
variable {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (H : Term (homogeneousPath (homotopyFiber f (Term.map f b))
      (homotopyFiberIntro f (Term.map f b) a p)
      (homotopyFiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b)))))
def projected := homogeneousPathMap (first f (Term.map f b)) H
def square := pathApp (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem bottom : (square f p H).reindex (endpointSub (total (interval Γ)) false) =
    pathApp (homogeneousPathMap f (projected f p H)) :=
  pathApp_zero (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem top : (square f p H).reindex (endpointSub (total (interval Γ)) true) =
    (Term.map f b).reindex (projection (interval Γ)) :=
  pathApp_one (pathOver f (Term.map f b) (projection (interval Γ)) (pathApp H))
theorem left : (square f p H).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_zero H)
  have hh := congrArg (fun z : (homotopyFiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := reindex (reindex B (projection A)) (projection (interval (total A))))
    (pair (𝟙 Γ) a) (p.val y).val (𝟙 y) r)
theorem right : (square f p H).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    (Term.map f b).reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  let y := Γ.elementsMk I γ
  have h := congrArg (fun z => z.val y) (pathApp_one H)
  have hh := congrArg (fun z : (homotopyFiber f (Term.map f b)).obj y =>
    (show B.obj y from z.2.val.val (𝟙 (extendObj A y z.1)) r)) h
  exact hh.trans (piInverseValue_map
    (A := interval (total A)) (B := reindex (reindex B (projection A)) (projection (interval (total A))))
    (pair (𝟙 Γ) b) ((homogeneousRefl (Term.map f b)).val y).val (𝟙 y) r)
noncomputable def comparison (F : Filling B) (hF : F.Lawful) :
    Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
      (homogeneousPathMap f (projected f p H)) p) :=
  OriginalSquareRectification.comparison F hF (homogeneousPathMap f (projected f p H)) p
    (square f p H) (bottom f p H) (top f p H) (left f p H) (right f p H)
end SquareKit.Cubical.Presheaf.OriginalFiberRectification

namespace SquareKit.Cubical.Presheaf.OriginalChosenFiberTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    {a b : Term A} (p : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (c : HomotopyContractible (homotopyFiber f (Term.map f b)))
abbrev z₀ := homotopyFiberIntro f (Term.map f b) a p
abbrev z₁ := homotopyFiberIntro f (Term.map f b) b (homogeneousRefl (Term.map f b))
abbrev π := OriginalFiberRectification.first f (Term.map f b)
noncomputable def fiberPath :=
  let F := homotopyFiberFilling f (Term.map f b) FA hFA FB hFB
  let hF := homotopyFiberFilling_lawful f (Term.map f b) FA hFA FB hFB
  homogeneousConcat F hF (Term.map (NativePathSingleton.reverseIso _ _).hom (c.pathTo (z₀ f p)))
    (c.pathTo (z₁ f (b := b)))
noncomputable def selected := homogeneousConcat FA hFA
  (Term.map (NativePathSingleton.reverseIso _ _).hom (homogeneousPathMap (π f (b := b)) (c.pathTo (z₀ f p))))
  (homogeneousPathMap (π f (b := b)) (c.pathTo (z₁ f (b := b))))
theorem projected_eq : homogeneousPathMap (π f (b := b)) (fiberPath f FA hFA FB hFB p c) =
    selected f FA hFA p c := by
  let D := homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    ((Term.map f b).reindex (projection A))
  let G : Filling D := pathFilling (FB.reindex (projection (interval (total A)) ≫ projection A))
    (hFB.reindex _) _ _
  let hG := pathFilling_lawful (FB.reindex (projection (interval (total A)) ≫ projection A)) (hFB.reindex _)
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) ((Term.map f b).reindex (projection A))
  let p₀ := c.pathTo (z₀ f p)
  let p₁ := c.pathTo (z₁ f (b := b))
  have he : homogeneousPathMap (π f (b := b)) (Term.map (NativePathSingleton.reverseIso _ _).hom p₀) =
      Term.map (NativePathSingleton.reverseIso _ _).hom (homogeneousPathMap (π f (b := b)) p₀) := by
    apply pathApp_injective
    rfl
  exact (StructureIdentity.Coherence.SigmaConcat.concat_first FA hFA G hG
    (Term.map (NativePathSingleton.reverseIso _ _).hom p₀) p₁).trans
    (congrArg (fun t => homogeneousConcat FA hFA t (homogeneousPathMap (π f (b := b)) p₁)) he)
noncomputable def triangle : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f b))
    (homogeneousPathMap f (selected f FA hFA p c)) p) :=
  Term.map (OriginalSquareRectification.endpointIso
    (congrArg (homogeneousPathMap f) (projected_eq f FA hFA FB hFB p c)) rfl).hom
    (OriginalFiberRectification.comparison f p (fiberPath f FA hFA FB hFB p c) FB hFB)
end SquareKit.Cubical.Presheaf.OriginalChosenFiberTriangle

namespace SquareKit.Cubical.Presheaf.OriginalChosenLeftTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (h : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
abbrev σ := projection A
abbrev f' := Functor.whiskerLeft (σ (A := A)).mapElements f
abbrev g' := Functor.whiskerLeft (σ (A := A)).mapElements g
abbrev a := generic A
abbrev b := Term.map (f' (f := f)) (a (A := A))
abbrev q := homogeneousReindex h (pair (σ (A := A)) (b (f := f)))
abbrev c := NativePathSingleton.fiberAt (E.reindex (σ (A := A))) (b (f := f))
theorem selected_eq :
    OriginalChosenFiberTriangle.selected (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _) (q g h) (c E) =
      E.chosenLeftInverse FA hFA g h := by
  apply pathApp_injective
  rfl
noncomputable def triangle :=
  let T := OriginalChosenFiberTriangle.triangle (a := Term.map (g' g) (b (f := f))) (b := a (A := A)) (f' (f := f)) (FA.reindex (σ (A := A))) (hFA.reindex _)
    (FB.reindex (σ (A := A))) (hFB.reindex _) (q g h) (c E)
  Term.map (OriginalSquareRectification.endpointIso
    (congrArg (homogeneousPathMap (f' (f := f))) (selected_eq E FA hFA g h)) rfl).hom T
end SquareKit.Cubical.Presheaf.OriginalChosenLeftTriangle

namespace SquareKit.Cubical.Presheaf.GenericTotalTriangle
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def triangle := OriginalChosenLeftTriangle.triangle E FA hFA FB hFB
  (TotalRecovery.inverse f E) (TotalRecovery.rightInverse f E)
end SquareKit.Cubical.Presheaf.GenericTotalTriangle
namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def domainFilling := equivalencesFilling D s t
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (NativeDecode.filling b) (NativeDecode.filling_lawful b)
noncomputable def codomainFilling : {F : Filling (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t)) // F.Lawful} :=
  let O := objectsFilling D Γ
  ⟨pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t),
    pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t)⟩
noncomputable def triangle := GenericTotalTriangle.triangle (explicitMap D a s b t) (explicitEquivalence D a s b t)
  (domainFilling D a b s t).1 (domainFilling D a b s t).2 (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle

namespace SquareKit.Cubical.Cartesian.GenericTotalTriangle
open CategoryTheory StructuredIdentity
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
noncomputable def triangle := NativeChosenLeftTriangle.triangle E FA hFA FB hFB
  (TotalRecovery.inverse f E) (TotalRecovery.rightInverse f E)
end SquareKit.Cubical.Cartesian.GenericTotalTriangle
namespace SquareKit.Cubical.Cartesian.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def domainFilling := equivalencesFilling D s t
  (NativeDecode.filling a) (NativeDecode.filling_lawful a) (NativeDecode.filling b) (NativeDecode.filling_lawful b)
noncomputable def codomainFilling : {F : Filling (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t)) // F.Lawful} :=
  let O := objectsFilling D Γ
  ⟨pathFilling (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t),
    pathFilling_lawful (O.1.reindex (projection (interval Γ))) (O.2.reindex _) (objectOf D a s) (objectOf D b t)⟩
noncomputable def triangle := GenericTotalTriangle.triangle (explicitMap D a s b t) (explicitEquivalence D a s b t)
  (domainFilling D a b s t).1 (domainFilling D a b s t).2 (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
end SquareKit.Cubical.Cartesian.StructuredChosenTriangle

set_option autoImplicit false
set_option warningAsError true


set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryNaturality
open CategoryTheory
open EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f g : A ⟶ B)
variable (H : Term (homogeneousPath (reindex B (projection A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
  (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
def evaluate (a : Term A) := homogeneousReindex H (pair (𝟙 Γ) a)
def square {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  pathApp (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_zero {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousPathMap f p) := by
  exact pathApp_zero (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
theorem square_one {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (endpointSub (total (interval Γ)) true) =
      pathApp (homogeneousPathMap g p) := by
  exact pathApp_one (homogeneousReindex H (pair (projection (interval Γ)) (pathApp p)))
set_option backward.isDefEq.respectTransparency false in
theorem square_left {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = pathApp (evaluate f g H a) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  have hp := congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero p)
  change (H.val (extendObj A (Γ.elementsMk I γ) (((pathApp p).reindex (endpointSub Γ false)).val (Γ.elementsMk I γ)))).val.val (𝟙 _) r = _
  rw [hp]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem square_right {a b : Term A} (p : Term (homogeneousPath A a b)) :
    Term.reindex (square f g H p) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = pathApp (evaluate f g H b) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  have hp := congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one p)
  change (H.val (extendObj A (Γ.elementsMk I γ) (((pathApp p).reindex (endpointSub Γ true)).val (Γ.elementsMk I γ)))).val.val (𝟙 _) r = _
  rw [hp]
  rfl
end SquareKit.Cubical.Presheaf.RecoveryNaturality

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.OriginalTailSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b : Term A} (p : Term (homogeneousPath A a b))
def clock (Γ : Context.{u}) := reverseInterval (total (interval Γ)) ≫ scaleInterval Γ
def square : Term (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))) :=
  (pathApp p).reindex (clock Γ)
theorem bottom : (square p).reindex (endpointSub (total (interval Γ)) false) = pathApp p := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet r.down (Cube.comp (Cube.endpoint I.unop false) Cube.reversal)⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_one]
  rfl
theorem top : (square p).reindex (endpointSub (total (interval Γ)) true) = a.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet r.down (Cube.comp (Cube.endpoint I.unop true) Cube.reversal)⟩ = _
  erw [Cube.endpoint_reversal, Cube.meet_zero]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).1
theorem left : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) = a.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet (Cube.endpoint I.unop false) (Cube.comp r.down Cube.reversal)⟩ = _
  have hz : Cube.meet (Cube.endpoint I.unop false) (Cube.comp r.down Cube.reversal) = Cube.endpoint I.unop false := by
    refine Quotient.inductionOn r.down ?_
    intro r
    exact Quotient.sound (fun i => (Expr.Conv.meet_comm _ _).trans (.meet_zero _))
  erw [hz]
  exact ((p.val (Γ.elementsMk I γ)).property (𝟙 _)).1
theorem right : (square p).reindex (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) = (pathApp p).reindex (reverseInterval Γ) := by
  apply Term.ext
  intro x
  rcases x with @⟨I, γ, r⟩
  change ULift.{u} (Cube.Hom I.unop ⟨1⟩) at r
  change (p.val (Γ.elementsMk I γ)).val.val (𝟙 _) ⟨Cube.meet (Cube.endpoint I.unop true) (Cube.comp r.down Cube.reversal)⟩ = _
  erw [Cube.one_meet]
  rfl
end SquareKit.Cubical.Presheaf.OriginalTailSquare

namespace SquareKit.Cubical.Presheaf.OriginalSideTube
open CategoryTheory
universe u
abbrev line (Γ : Context.{u}) := total (interval Γ)
abbrev sq (Γ : Context.{u}) := line (line Γ)
abbrev sqBase (Γ : Context.{u}) := projection (interval (line Γ)) ≫ projection (interval Γ)
abbrev cubeBase (Γ : Context.{u}) := projection (interval (sq Γ)) ≫ sqBase Γ
abbrev sides (Γ : Context.{u}) := (intervalFace (line Γ) false).join (intervalFace (line Γ) true)
variable {Γ : Context.{u}} {A : Family Γ}
    (l r : Term (reindex A (sqBase Γ)))
noncomputable def tube : PartialSection (reindex A (cubeBase Γ))
    ((sides Γ).reindex (projection (interval (sq Γ)))) :=
  (endpointBoundary (reindex A (cubeBase Γ)) l r).reindex (swapIntervals (line Γ))
theorem zero (z : (line (sq Γ)).Elements)
    (h : ((sides Γ).reindex (projection (interval (sq Γ)))).Full z)
    (hz : ((intervalFace (line Γ) false).reindex (projection (interval (sq Γ)))).Full z) :
    (tube l r).val z h = l.val ((projection (interval (sq Γ))).mapElements.obj
      ((swapIntervals (line Γ)).mapElements.obj z)) := by
  change (endpointBoundary (reindex A (cubeBase Γ)) l r).val ((swapIntervals (line Γ)).mapElements.obj z) h = _
  exact (endpointBoundary_zero (reindex A (cubeBase Γ)) l r ((swapIntervals (line Γ)).mapElements.obj z) h hz).trans
    (eq_of_heq (endpointSection_val (reindex A (cubeBase Γ)) false l ((swapIntervals (line Γ)).mapElements.obj z) hz))
theorem one (z : (line (sq Γ)).Elements)
    (h : ((sides Γ).reindex (projection (interval (sq Γ)))).Full z)
    (hz : ((intervalFace (line Γ) true).reindex (projection (interval (sq Γ)))).Full z) :
    (tube l r).val z h = r.val ((projection (interval (sq Γ))).mapElements.obj
      ((swapIntervals (line Γ)).mapElements.obj z)) := by
  change (endpointBoundary (reindex A (cubeBase Γ)) l r).val ((swapIntervals (line Γ)).mapElements.obj z) h = _
  exact (endpointBoundary_one (reindex A (cubeBase Γ)) l r ((swapIntervals (line Γ)).mapElements.obj z) h hz).trans
    (eq_of_heq (endpointSection_val (reindex A (cubeBase Γ)) true r ((swapIntervals (line Γ)).mapElements.obj z) hz))
end SquareKit.Cubical.Presheaf.OriginalSideTube

namespace SquareKit.Cubical.Presheaf.OriginalSquareCancellation
open CategoryTheory OriginalSideTube
universe u
variable {Γ : Context.{u}} {A : Family Γ} {a b c : Term A}
    (p q : Term (homogeneousPath A a b)) (R : Term (homogeneousPath A b c))
abbrev row (p : Term (homogeneousPath A a b)) := (pathApp p).reindex (projection (interval (line Γ)))
abbrev tail := OriginalTailSquare.square R
abbrev swapXY (Γ : Context.{u}) := liftSub (interval (sq Γ)) (swapIntervals Γ)
abbrev faceX (Γ : Context.{u}) := (sides Γ).reindex (swapIntervals Γ)
abbrev faces (Γ : Context.{u}) := (sides Γ).join (faceX Γ)
noncomputable def tubeY := OriginalSideTube.tube (row p) (tail R)
noncomputable def tubeX := (OriginalSideTube.tube (row q) (tail R)).reindex (swapXY Γ)
theorem compatible : (tubeY p R).Compatible (tubeX q R) := by
  intro z hy hx
  rcases (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj z)).mp hy with hy0 | hy1
  · rcases (Cofibration.full_join _ _ ((swapIntervals Γ).mapElements.obj
      ((projection (interval (sq Γ))).mapElements.obj z))).mp hx with hx0 | hx1
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.zero _ _ z hy hy0, OriginalSideTube.zero _ _ ((swapXY Γ).mapElements.obj z) hx hx0]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hy0
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hx0
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop false⟩ at ey
      change x = ⟨Cube.endpoint I.unop false⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero p)).trans
        (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_zero q)).symm
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.zero _ _ z hy hy0, OriginalSideTube.one _ _ ((swapXY Γ).mapElements.obj z) hx hx1]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hy0
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hx1
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop false⟩ at ey
      change x = ⟨Cube.endpoint I.unop true⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one p)).trans
        (congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (OriginalTailSquare.left R)).symm
  · rcases (Cofibration.full_join _ _ ((swapIntervals Γ).mapElements.obj
      ((projection (interval (sq Γ))).mapElements.obj z))).mp hx with hx0 | hx1
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.one _ _ z hy hy1, OriginalSideTube.zero _ _ ((swapXY Γ).mapElements.obj z) hx hx0]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hy1
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mp hx0
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop true⟩ at ey
      change x = ⟨Cube.endpoint I.unop false⟩ at ex
      subst y
      subst x
      exact (congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) k)) (OriginalTailSquare.left R)).trans
        (congrArg (fun t => t.val (Γ.elementsMk I γ)) (pathApp_one q)).symm
    · change (OriginalSideTube.tube (row p) (tail R)).val z hy =
        (OriginalSideTube.tube (row q) (tail R)).val ((swapXY Γ).mapElements.obj z) hx
      erw [OriginalSideTube.one _ _ z hy hy1, OriginalSideTube.one _ _ ((swapXY Γ).mapElements.obj z) hx hx1]
      have ey := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hy1
      have ex := (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mp hx1
      rcases z with @⟨I, ⟨⟨γ,x⟩,y⟩,k⟩
      change y = ⟨Cube.endpoint I.unop true⟩ at ey
      change x = ⟨Cube.endpoint I.unop true⟩ at ex
      subst y
      subst x
      rfl
noncomputable def tube : PartialSection (reindex A (cubeBase Γ))
    ((faces Γ).reindex (projection (interval (sq Γ)))) :=
  (tubeY p R).glue (tubeX q R) (compatible p q R)
end SquareKit.Cubical.Presheaf.OriginalSquareCancellation

namespace SquareKit.Cubical.Presheaf.OriginalSideTube
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ}
    (l r z : Term (reindex A (sqBase Γ)))
    (hl : l.reindex (endpointSub (line Γ) false) = z.reindex (endpointSub (line Γ) false))
    (hr : r.reindex (endpointSub (line Γ) false) = z.reindex (endpointSub (line Γ) true))
include hl hr in
theorem source (x : (sq Γ).Elements) (h : (sides Γ).Full x) :
    (tube l r).val ((endpointSub (sq Γ) false).mapElements.obj x) h = z.val x := by
  rcases (Cofibration.full_join _ _ x).mp h with h0 | h1
  · erw [zero l r ((endpointSub (sq Γ) false).mapElements.obj x) h h0]
    have e := (Cofibration.full_endpoint (generic (interval (line Γ))) false x).mp h0
    rcases x with @⟨I, ⟨γ,x⟩,y⟩
    change y = ⟨Cube.endpoint I.unop false⟩ at e
    subst y
    exact congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) x)) hl
  · erw [one l r ((endpointSub (sq Γ) false).mapElements.obj x) h h1]
    have e := (Cofibration.full_endpoint (generic (interval (line Γ))) true x).mp h1
    rcases x with @⟨I, ⟨γ,x⟩,y⟩
    change y = ⟨Cube.endpoint I.unop true⟩ at e
    subst y
    exact congrArg (fun t => t.val (extendObj (interval Γ) (Γ.elementsMk I γ) x)) hr
end SquareKit.Cubical.Presheaf.OriginalSideTube

namespace SquareKit.Cubical.Presheaf.OriginalSquareCancellation
open CategoryTheory OriginalSideTube
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (p q : Term (homogeneousPath A a b)) (R : Term (homogeneousPath A b c))
    (z : Term (reindex A (sqBase Γ)))
    (hb : z.reindex (endpointSub (line Γ) false) = pathApp p)
    (ht : z.reindex (endpointSub (line Γ) true) = pathApp R)
    (hl : z.reindex (liftSub (interval (line Γ)) (endpointSub Γ false)) = pathApp q)
    (hr : z.reindex (liftSub (interval (line Γ)) (endpointSub Γ true)) = pathApp R)
noncomputable def box : OpenBox (reindex A (cubeBase Γ)) (faces Γ) where
  tube := tube p q R
  base := z
  boundary x h := by
    rcases (Cofibration.full_join _ _ x).mp h with hy | hx
    · exact (glueValue_left (tubeY p R) (tubeX q R) _ h hy).trans
        (OriginalSideTube.source (row p) (tail R) z hb.symm ((OriginalTailSquare.bottom R).trans ht.symm) x hy)
    · exact (glueValue_right (tubeY p R) (tubeX q R) (compatible p q R) _ h hx).trans
        (OriginalSideTube.source (row q) (tail R) (z.reindex (swapIntervals Γ)) hl.symm
          ((OriginalTailSquare.bottom R).trans hr.symm) ((swapIntervals Γ).mapElements.obj x) hx)
noncomputable def filling := F.fill (cubeBase Γ) (faces Γ) (box p q R z hb ht hl hr)
noncomputable def result := (filling F p q R z hb ht hl hr).reindex (endpointSub (sq Γ) true)

include hF in
theorem fillingY (x : (line (sq Γ)).Elements)
    (hy : ((sides Γ).reindex (projection (interval (sq Γ)))).Full x) :
    (filling F p q R z hb ht hl hr).val x = (tubeY p R).val x hy := by
  have h : ((faces Γ).reindex (projection (interval (sq Γ)))).Full x :=
    (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj x)).mpr (Or.inl hy)
  exact ((hF.fills _ _ (box p q R z hb ht hl hr)).2 x h).trans
    (glueValue_left (tubeY p R) (tubeX q R) x h hy)
include hF in
theorem fillingX (x : (line (sq Γ)).Elements)
    (hx : ((faceX Γ).reindex (projection (interval (sq Γ)))).Full x) :
    (filling F p q R z hb ht hl hr).val x = (tubeX q R).val x hx := by
  have h : ((faces Γ).reindex (projection (interval (sq Γ)))).Full x :=
    (Cofibration.full_join _ _ ((projection (interval (sq Γ))).mapElements.obj x)).mpr (Or.inr hx)
  exact ((hF.fills _ _ (box p q R z hb ht hl hr)).2 x h).trans
    (glueValue_right (tubeY p R) (tubeX q R) (compatible p q R) x h hx)
include hF in
theorem bottom : (result F p q R z hb ht hl hr).reindex (endpointSub (line Γ) false) = pathApp p := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((endpointSub (line Γ) false).mapElements.obj x)
  have he : (intervalFace (line Γ) false).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mpr rfl
  have hside : (sides Γ).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_join _ _ _).mpr (Or.inl he)
  have e := (fillingY F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.zero (row p) (tail R) w hside he)
  exact e
include hF in
theorem top : (result F p q R z hb ht hl hr).reindex (endpointSub (line Γ) true) = b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((endpointSub (line Γ) true).mapElements.obj x)
  have he : (intervalFace (line Γ) true).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mpr rfl
  have hside : (sides Γ).Full ((projection (interval (sq Γ))).mapElements.obj w) :=
    (Cofibration.full_join _ _ _).mpr (Or.inr he)
  have e := (fillingY F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.one (row p) (tail R) w hside he)
  exact e.trans (congrArg (fun t => t.val x) (OriginalTailSquare.top R))
include hF in
theorem left : (result F p q R z hb ht hl hr).reindex (liftSub (interval (line Γ)) (endpointSub Γ false)) = pathApp q := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((liftSub (interval (line Γ)) (endpointSub Γ false)).mapElements.obj x)
  have he : (intervalFace (line Γ) false).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) false _).mpr rfl
  have hside : (sides Γ).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_join _ _ _).mpr (Or.inl he)
  have e := (fillingX F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.zero (row q) (tail R) ((swapXY Γ).mapElements.obj w) hside he)
  exact e
include hF in
theorem right : (result F p q R z hb ht hl hr).reindex (liftSub (interval (line Γ)) (endpointSub Γ true)) = b.reindex (projection (interval Γ)) := by
  apply Term.ext
  intro x
  let w := (endpointSub (sq Γ) true).mapElements.obj ((liftSub (interval (line Γ)) (endpointSub Γ true)).mapElements.obj x)
  have he : (intervalFace (line Γ) true).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_endpoint (generic (interval (line Γ))) true _).mpr rfl
  have hside : (sides Γ).Full ((swapIntervals Γ).mapElements.obj ((projection (interval (sq Γ))).mapElements.obj w)) :=
    (Cofibration.full_join _ _ _).mpr (Or.inr he)
  have e := (fillingX F hF p q R z hb ht hl hr w hside).trans
    (OriginalSideTube.one (row q) (tail R) ((swapXY Γ).mapElements.obj w) hside he)
  exact e.trans (congrArg (fun t => t.val x) (OriginalTailSquare.top R))
noncomputable def comparison : Term (homogeneousPath (homogeneousPath A a b) p q) :=
  OriginalSquareRectification.comparison F hF p q (result F p q R z hb ht hl hr)
    (bottom F hF p q R z hb ht hl hr) (top F hF p q R z hb ht hl hr)
    (left F hF p q R z hb ht hl hr) (right F hF p q R z hb ht hl hr)
end SquareKit.Cubical.Presheaf.OriginalSquareCancellation




namespace SquareKit.Cubical.Presheaf.RecoverySelfNaturality
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (f : A ⟶ A)
    (H : Term (homogeneousPath (reindex A (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A)) (generic A)))
    (a : Term A)
noncomputable def comparison : Term (homogeneousPath
    (homogeneousPath A (Term.map f (Term.map f a)) (Term.map f a))
    (homogeneousPathMap f (RecoveryNaturality.evaluate f (𝟙 A) H a))
    (RecoveryNaturality.evaluate f (𝟙 A) H (Term.map f a))) := by
  let R := RecoveryNaturality.evaluate f (𝟙 A) H a
  exact OriginalSquareCancellation.comparison F hF (homogeneousPathMap f R)
    (RecoveryNaturality.evaluate f (𝟙 A) H (Term.map f a)) R
    (RecoveryNaturality.square f (𝟙 A) H R)
    (RecoveryNaturality.square_zero f (𝟙 A) H R)
    (RecoveryNaturality.square_one f (𝟙 A) H R)
    (RecoveryNaturality.square_left f (𝟙 A) H R)
    (RecoveryNaturality.square_right f (𝟙 A) H R)
end SquareKit.Cubical.Presheaf.RecoverySelfNaturality

namespace SquareKit.Cubical.Presheaf.OtherChosenTriangle
open CategoryTheory
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} {f : A ⟶ B} (E : HomotopyEquivalence f)
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
    (H : Term (homogeneousPath (reindex B (projection B))
      (Term.map (Functor.whiskerLeft (projection B).mapElements f)
        (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
    (b : Term B)
abbrev R := homogeneousReindex H (pair (𝟙 Γ) b)
noncomputable def L := homogeneousReindex (E.chosenLeftInverse FA hFA g H) (pair (𝟙 Γ) (Term.map g b))
noncomputable def mapped : Term (homogeneousPath
    (homogeneousPath B (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b)))
    (homogeneousPathMap f (homogeneousPathMap g (R g H b)))
    (homogeneousPathMap f (L E FA hFA g H b))) := by
  let S := RecoverySelfNaturality.comparison FB hFB (g ≫ f) H b
  let σ := pair (𝟙 Γ) (Term.map g b)
  let f' := Functor.whiskerLeft (projection A).mapElements f
  let g' := Functor.whiskerLeft (projection A).mapElements g
  let v := Term.map f' (generic A)
  let J := EquivalenceFamilies.homogeneousReindexIso (reindex B (projection A))
    (Term.map f' (Term.map g' v)) v σ
  let T := homogeneousPathMap J.hom (homogeneousReindex
    (OriginalChosenLeftTriangle.triangle E FA hFA FB hFB g H) σ)
  let F := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _)
    (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b))
  let hF := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _)
    (Term.map f (Term.map g (Term.map f (Term.map g b)))) (Term.map f (Term.map g b))
  exact homogeneousConcat F hF S (Term.map (NativePathSingleton.reverseIso _ _).hom T)
noncomputable def comparison : Term (homogeneousPath
    (homogeneousPath A (Term.map g (Term.map f (Term.map g b))) (Term.map g b))
    (homogeneousPathMap g (R g H b)) (L E FA hFA g H b)) := by
  let x := Term.map g (Term.map f (Term.map g b))
  let y := Term.map g b
  let F := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) x y
  let hF := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) x y
  exact StructureIdentity.Coherence.reflectPath (HomotopyLevels.pathMap f x y)
    (HomotopyLevels.pathMapEquivalence f E FA hFA FB hFB x y) F hF
    (homogeneousPathMap g (R g H b)) (L E FA hFA g H b)
    (by
      have hp (v : Term (homogeneousPath A x y)) :
          Term.map (HomotopyLevels.pathMap f x y) v = homogeneousPathMap f v := by
        apply pathApp_injective
        rfl
      exact Term.map (OriginalSquareRectification.endpointIso
        (hp (homogeneousPathMap g (R g H b))).symm (hp (L E FA hFA g H b)).symm).hom
        (mapped E FA hFA FB hFB g H b))
end SquareKit.Cubical.Presheaf.OtherChosenTriangle

namespace SquareKit.Cubical.Presheaf.StructuredChosenTriangle
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
noncomputable def otherTriangle
    (p : Term (homogeneousPath (objects D Γ) (objectOf D a s) (objectOf D b t))) :=
  OtherChosenTriangle.comparison (explicitEquivalence D a s b t)
    (domainFilling D a b s t).1 (domainFilling D a b s t).2
    (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
    (explicitInverse D a s b t) (explicitRightInverse D a s b t) p
end SquareKit.Cubical.Presheaf.StructuredChosenTriangle

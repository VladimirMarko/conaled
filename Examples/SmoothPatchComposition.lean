import Examples.SmoothPatchAdjustment
import SquareKit.Internal.Cubical.SmoothPatchComposition

/-! Observe the actual chosen composition on patch inputs at the
empty cover, under final deletion and on a newly full face. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothPatchComposition
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite IndexedTree SmoothIndexedTree SmoothPatchAdjustment
open PatchInput (induced output)
universe u
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}
    {F : Composition q} (hF : F.Lawful)
    {L : Line P (PatchInput.all p)} {φ : Extent P} (b : Box (induced p q) L φ)

theorem drop_last (x : Value P X I) (f : X ⟶ Y) (hf) (g : Y ⟶ Z) :
    let y := output b hF x
    let t := Cube.endpoint I.unop true
    y.data.get (𝟙 I) f hf (.step t g (.last (Cube.endpoint _ false))) (Or.inl rfl) =
      (A.map g).app I (y.data.get (𝟙 I) f hf (.last t) rfl) := by
  intro y t
  simpa using y.data.omit_zero (𝟙 I) f hf (c := .step t g (.last (Cube.endpoint _ false)))
    (Or.inl rfl) (d := .last t) (by rfl) (.final t g)

theorem full_after_change (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J)
    (h : Face.Full (φ.val (move x f k))) :
    (output b hF x).act f k = b.tube (move x f k) h (Cube.endpoint _ true) :=
  (PatchInput.output_move b hF x f k).trans (PatchInput.output_full b hF _ h)

theorem empty_end {E D : Ordinary.{0}} {r : E ⟶ trees (𝟙 flags)} {C : Composition r} (hC : C.Lawful)
    {H : Line D (PatchInput.all (baseMap (𝟙 flags)))} {ψ : Extent D}
    (d : Box (induced _ r) H ψ) (x : Value D zero one) (a : Bool)
    (e : H.val x (Cube.endpoint _ true) = blank a) :
    (output d hC x).base = a ∧ (output d hC x).sieve = ⊥ :=
  ⟨congrArg PatchInput.base e, congrArg PatchInput.sieve e⟩

end Examples.SmoothPatchComposition

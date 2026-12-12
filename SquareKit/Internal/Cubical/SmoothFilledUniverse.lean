import SquareKit.Internal.Cubical.SmoothGenericBox
import SquareKit.Internal.Cubical.SmoothGlueLift
import SquareKit.Internal.Cubical.SmoothGlueComposition
import SquareKit.Internal.Cubical.SmoothRelativeClassification

/-! A single generic box gives uniform composition on filled codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u v

theorem SmallFibers.pull {A B V W : Ordinary.{u}} {a : A ⟶ W} {π : B ⟶ V}
    {α : A ⟶ B} {i : W ⟶ V} (hp : SmallFibers.{u, v} π) (s : IsPullback α a π i) :
    SmallFibers.{u, v} a := by
  intro X I w
  have : Small.{v} {b : Value B X I // atLabel π b = atLabel i w} := hp _
  let f : {x : Value A X I // atLabel a x = w} →
      {b : Value B X I // atLabel π b = atLabel i w} :=
    fun x => ⟨atLabel α x.val, (Patching.square s.w x.val).trans (congrArg (atLabel i) x.property)⟩
  apply small_of_injective (f := f)
  intro x y h
  exact Subtype.ext (Types.ext_of_isPullback ((s.app X).app I)
    (congrArg (fun z => z.val) h) (x.property.trans y.property.symm))

namespace Mixed.Decoding
variable {W : Ordinary.{u+1}} (θ : Extent W) (i : W ⟶ baseCodes)
    (L : Line θ.part baseCodes) (h : L.atEnd false = θ.incl ≫ i)

abbrev endpoints (h : L.atEnd false = θ.incl ≫ i) :
    EndpointData θ (pullback.snd decoderMap i) decoderMap i (pullback.fst decoderMap i)
      (pullback.fst decoderMap (L.atEnd true)) (pullback.snd decoderMap (L.atEnd true)) :=
  ⟨L, h, IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩

include h in
theorem complete_box : ∃ c : W ⟶ baseCodes, θ.incl ≫ c = L.atEnd true := by
  let D := endpoints θ i L h
  let g := D.glue composition_lawful
  have hf := Composition.pull_lawful composition_lawful D.near
  have hg := Composition.pull_lawful composition_lawful D.far
  have he := D.lawful composition_lawful
  have s : SmallFibers.{u+1, u} decoderMap := universal_small underlying.{u}
  have small : SmallFibers.{u+1, u} g.proj := g.small (SmallFibers.pull s D.near) (SmallFibers.pull s D.far)
  obtain ⟨c, _, _, hc, _⟩ := Realign.classify small (g.compose_lawful he hf hg)
    g.square D.far (g.recover he hf hg)
  exact ⟨c, hc⟩

abbrev solution := complete_box (OpenBox.extent baseCodes.{u}) (OpenBox.base _)
  (OpenBox.sides _) (OpenBox.start _)

def universeComposition : Composition (toUnit baseCodes.{u}) :=
  OpenBox.composition solution.choose

theorem universeComposition_lawful : universeComposition.{u}.Lawful :=
  OpenBox.lawful solution.choose_spec

end Mixed.Decoding
end SquareKit.Cubical.SmoothModes

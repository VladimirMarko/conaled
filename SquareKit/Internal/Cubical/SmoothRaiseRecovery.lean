import SquareKit.Internal.Cubical.SmoothPatchDetection
import SquareKit.Internal.Cubical.SmoothDisplayCode
import SquareKit.Internal.Cubical.SmoothRaiseAssembly
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Detect equality of operations from their restrictions to raised small probes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree StageBox PathStart
open SmoothModes.Composition
universe u v
variable {A B W V : Ordinary.{max u v}} {P : Ordinary.{u}}
    {p : A ⟶ W} {q : B ⟶ V}

def Line.raisedTrace (K : Line (raise.{u, v}.obj P) W) :
    raise.{u, v}.obj (cylinder P) ⟶ W :=
  transformation (fun z => K.val ⟨z.down.x⟩ z.down.r)
    (by
      intro X Y I J z f k
      exact (K.natural ⟨z.down.x⟩ z.down.r f k).trans
        (congrArg (fun s : Box.Side (Extent.top P) Y J => K.val ⟨s.x⟩ s.r)
          (Box.Side.move_eq z.down f k).symm))

namespace ProbeSquares
variable (d : ProbeSquares.{u, v} p q)
    {F G : Composition p} {R T : Patching (Projection.ofMap p)}

theorem comp_ext (hF : F.Lawful) (hG : G.Lawful)
    (e : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
      Composition.pull hF (d.input s) = Composition.pull hG (d.input s)) : F = G := by
  apply Composition.ext_of_pulls hF hG
  intro D K X I x
  let m := probeMap.{u, v} (X := X) (I := I) x
  let s := (K.reindex m).raisedTrace
  let H := (Line.fromTrace (𝟙 (cylinder (probe.{u} X I)))).up.{u, v}
  exact ⟨_, _, _, m, ⟨origin X I⟩, _, _, _, d.input s, H, probeMap_origin _, rfl, e s⟩

theorem patch_ext (e : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
    R.pull (d.input s) = T.pull (d.input s)) : R = T := by
  apply Patching.ext_of_pulls
  intro X I w
  let s := probeMap.{u, v} (X := X) (I := I) w
  exact ⟨_, _, _, _, _, d.input s, ⟨origin X I⟩, probeMap_origin w, e s⟩

variable {H : Composition q}
def displayCode (hF : F.Lawful) (hH : H.Lawful)
    (e : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
      Composition.pull hF (d.input s) = Composition.pull hH (d.output s)) : DisplayCode F hH where
  code := d.code.assemble
  map := d.labels.assemble
  square := d.square
  recover := by
    apply d.comp_ext (pull_lawful _ _) hF
    intro P s
    rw [e, Composition.pull_paste]
    exact Mixed.Decoding.comp_pull_eq _ _ hH (d.read s) (d.code.read s)

def localCode (L : LocalOperations p) (K : LocalOperations q)
    (e : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
      Composition.pull L.lawful (d.input s) = Composition.pull K.lawful (d.output s))
    (k : ∀ {P : Ordinary.{u}} (s : raise.{u, v}.obj P ⟶ W),
      L.patch.pull (d.input s) = K.patch.pull (d.output s)) : LocalCode L K where
  toDisplayCode := d.displayCode L.lawful K.lawful e
  patches := by
    apply d.patch_ext
    intro P s
    rw [k, Patching.pull_paste]
    exact Mixed.Decoding.patch_pull_eq _ _ _ (d.read s) (d.code.read s)
end ProbeSquares
end SquareKit.Cubical.SmoothModes

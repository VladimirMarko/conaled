import SquareKit.Internal.Cubical.SmoothPatchComposition
import SquareKit.Internal.Cubical.SmoothTreeSize

/-! Smallness of coherent lifts, fixing the entire base datum first. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u v
variable {A M W : Ordinary.{u}} {q : A ⟶ M}

theorem SmallFibers.induced (p : M ⟶ W) (h : SmallFibers.{u, v} q) :
    SmallFibers.{u, v} (PatchInput.induced p q) := by
  intro X I x
  let D (Z : Siteᵒᵖ) (J : Cubeᵒᵖ) (m : Value M Z J) :=
    {a : Value A Z J // atLabel q a = m}
  let Code := ∀ (J : Cubeᵒᵖ) (k : I ⟶ J) (Y Z : Siteᵒᵖ) (f : X ⟶ Y)
    (hf : PLift (x.sieve f.unop)) (c : Chain J Y Z) (hc : PLift c.Valid),
      D Z J (x.data.get k f hf.down c hc.down)
  have : Small.{v} Code := by
    have : ∀ Z J m, Small.{v} (D Z J m) := fun _ _ m => h m
    unfold Code
    infer_instance
  let F := {z : PatchInput (q ≫ p) X I // atLabel (PatchInput.induced p q) z = x}
  have s (z : F) : z.val.sieve = x.sieve := congrArg PatchInput.sieve z.property
  have b (z : F) : z.val.base = x.base := congrArg PatchInput.base z.property
  let f : F → Code := fun z J k Y Z g hg c hc =>
    let hc := hc.down
    let hg := hg.down
    have a : z.val.sieve g.unop := (s z).symm ▸ hg
    have e : ∀ (x y : PatchInput p X I), x = y → ∀ hx hy,
        x.data.get k g hx c hc = y.data.get k g hy c hc := by
      rintro _ _ rfl _ _
      rfl
    ⟨z.val.data.get k g a c hc, e _ _ z.property a hg⟩
  apply small_of_injective (f := f)
  intro z w a
  apply Subtype.ext
  refine PatchInput.ext ((s z).trans (s w).symm) ((b z).trans (b w).symm) ?_
  intro J k Y Z g hg _ c hc
  have hx : x.sieve g.unop := s z ▸ hg
  exact congrArg (fun t : Code => (t J k Y Z g ⟨hx⟩ c ⟨hc⟩).val) a

end SquareKit.Cubical.SmoothModes

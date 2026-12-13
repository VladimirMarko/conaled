import SquareKit.Internal.Cubical.SmoothCrispInputs
import SquareKit.Internal.Cubical.SmoothPointInduction
import SquareKit.Internal.Cubical.SmoothCrispRule
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-! Reconstruct a mixed diagonal without importing the mixed lifting result. -/
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Points.Trial
open CategoryTheory IndexedTree Presheaf StageFilling
universe u
variable {A W M D : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ D}
    {F : Composition q} (hF : F.Lawful)
    {a : δ (A.obj here) ⟶ M} {v : δ ((trees π).obj here) ⟶ D}

include hF in
theorem atPoint {a' : A.obj here ⟶ M.obj here} {v' : (trees π).obj here ⟶ D.obj here}
    (s : CommSq a' ((includeLeaf π).app here) (q.app here) v') :
    Nonempty s.LiftStruct := by
  obtain ⟨t,l,r⟩ := lift π a' v' (p := q.app here) s.w (Flat.Pair.stagesAt hF).compose_lawful
  exact ⟨⟨t,l,r⟩⟩

include hF in
theorem reconstruct (h : a ≫ q = Flat.raw.map (includeLeaf π) ≫ v) :
    ∃ t : δ ((trees π).obj here) ⟶ M,
      Flat.raw.map (includeLeaf π) ≫ t = a ∧ t ≫ q = v := by
  let s : CommSq a (constantMode.inverseImage.map ((includeLeaf π).app here)) q v := ⟨h⟩
  have result : Nonempty s.LiftStruct :=
    Nonempty.map (s.rightAdjointLiftStructEquiv constantMode.adjunction).symm
      (atPoint hF (s.right_adjoint constantMode.adjunction))
  obtain ⟨w⟩ := result
  exact ⟨w.l,w.fac_left,w.fac_right⟩

/-- Change the test object by any arrow. The same point diagonal is
specialized on both sides. No compatibility between fresh choices is used. -/
theorem specialize {B : Context.{u}} (k : B ⟶ (trees π).obj here)
    (s : CommSq a (constantMode.inverseImage.map ((includeLeaf π).app here)) q v)
    (w : (s.right_adjoint constantMode.adjunction).LiftStruct) :
    constantMode.inverseImage.map k ≫
        ((s.rightAdjointLiftStructEquiv constantMode.adjunction).symm w).l =
      (constantMode.adjunction.homEquiv B M).symm (k ≫ w.l) :=
  (constantMode.adjunction.homEquiv_naturality_left_symm k w.l).symm

end SquareKit.Cubical.SmoothModes.Points.Trial

namespace SquareKit.Cubical.SmoothModes.Crisp.Trial
open CategoryTheory IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} (p : A ⟶ K) (θ : δ (V p) ⟶ D)
    {q : M ⟶ D} {F : Composition q} (hF : F.Lawful)

include hF in
private theorem solution :
    ∃ z : δ (V (last p θ q)) ⟶ M,
      delta (j (last p θ q)) ≫ z = datum p θ q ∧ z ≫ q = family p θ q :=
  Points.Trial.reconstruct (π := delta (last p θ q))
    hF (v := family p θ q) (datum_over p θ q)

def chosen := (solution p θ hF).choose

theorem branch : delta (j (last p θ q)) ≫ chosen p θ hF = datum p θ q :=
  (solution p θ hF).choose_spec.1

theorem over : chosen p θ hF ≫ q = family p θ q :=
  (solution p θ hF).choose_spec.2

theorem sides : Vertical.Along q (delta (j (last p θ q)) ≫ family p θ q)
    (fun b : Bool => if b then datum p θ q else delta (j (last p θ q)) ≫ chosen p θ hF) := by
  constructor
  intro b
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    erw [Category.assoc, over]
  · exact datum_over p θ q

/-- The computation is chosen before the parameter and its substitution. -/
theorem computation :
    ∃ w, w ≫ (sides p θ hF).display = 𝟙 _ ∧
      ∀ (P : Ordinary.{u}) (k : P ⟶ δ (Limits.pullback p (branches p θ q))),
        (k ≫ delta (j (last p θ q))) ≫ chosen p θ hF = k ≫ datum p θ q ∧
        (sides p θ hF).line (k ≫ w) = Line.const (k ≫ datum p θ q) := by
  have hex : ∃ w, w ≫ (sides p θ hF).display = 𝟙 _ ∧
      (sides p θ hF).line w = Line.const (datum p θ q) := by
    apply Vertical.Along.line_exists
    · rw [Category.id_comp]
      intro X I s r
      exact congrArg (fun f => atLabel f s) (datum_over p θ q)
    · intro b
      rw [Category.id_comp]
      cases b
      · exact (branch p θ hF).symm
      · rfl
  obtain ⟨w,hw,hl⟩ := hex
  refine ⟨w,hw,fun P k => ⟨?_,?_⟩⟩
  · rw [Category.assoc, branch]
  · rw [Vertical.Along.line_pre, hl]
    rfl

end SquareKit.Cubical.SmoothModes.Crisp.Trial

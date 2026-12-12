import SquareKit.Internal.Cubical.SmoothPathChange
import SquareKit.Internal.Cubical.SmoothInverseChange
import SquareKit.Internal.Cubical.SmoothPathLower

/-! Two successive parameter changes and the constant path at the original level. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothPathPair
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree Vertical
universe u
variable {X W P Q : Ordinary.{u+1}} {p : X ⟶ W} {a : Bool → (W ⟶ X)}
    (e : Along p (𝟙 W) a) {F : Composition p} (hF : F.Lawful)
    (hp : SmallFibers.{u+1, u} p) (s : P ⟶ W) (t : Q ⟶ P)

theorem atParam (e : Along p (𝟙 W) a) (s : P ⟶ W) : Along p s (fun i => s ≫ a i) :=
  ⟨fun i => by rw [Category.assoc, e.over, Category.comp_id]⟩

include hF hp in
theorem twice :
    ∃ (c : e.Comparison) (d : (atParam e s).Comparison) (b : (atParam e (t ≫ s)).Comparison)
      (m : trees (atParam e s).display ⟶ trees e.display)
      (n : trees (atParam e (t ≫ s)).display ⟶ trees (atParam e s).display)
      (r : (atParam e s).boxed.total ⟶ e.boxed.total)
      (u : (atParam e (t ≫ s)).boxed.total ⟶ (atParam e s).boxed.total),
      IsPullback m (baseMap (atParam e s).display) (baseMap e.display) s ∧
      IsPullback n (baseMap (atParam e (t ≫ s)).display) (baseMap (atParam e s).display) t ∧
      IsPullback r (atParam e s).boxed.display e.boxed.display s ∧
      IsPullback u (atParam e (t ≫ s)).boxed.display (atParam e s).boxed.display t ∧
      c.inverse.Restricts d.inverse m r ∧ d.inverse.Restricts b.inverse n u ∧
      c.inverse.Restricts b.inverse (n ≫ m) (u ≫ r) := by
  have h : IsPullback (𝟙 X) p p (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨c⟩ := e.compare_sections hF hp
  obtain ⟨⟨l⟩, ⟨r⟩⟩ := Along.changes h (i := s) (fun _ => Category.comp_id _) (atParam e s) e
  obtain ⟨d, k⟩ := Along.Comparison.restrict_exists h l r c
  obtain ⟨⟨j⟩, ⟨u⟩⟩ := Along.changes h (i := t) (fun _ => (Category.comp_id _).trans
    (Category.assoc _ _ _)) (atParam e (t ≫ s)) (atParam e s)
  obtain ⟨b, o⟩ := Along.Comparison.restrict_exists h j u d
  exact ⟨c, d, b, _, _, _, _, mapTrees_pullback l.square, mapTrees_pullback j.square,
    r.square, u.square, k, o, k.paste o⟩

section
variable {X W : Ordinary.{u}} {p : X ⟶ W} {x : W ⟶ X}
    {G : Composition p} (hG : G.Lawful) (hx : x ≫ p = 𝟙 W)

include hG hx in
theorem reflexivity :
    ∃ c : Reflected p (fun _ => x), ∃ z : W ⟶ paths p (fun _ => x),
      eval z = Line.const x ∧ eval (z ≫ includeLeaf _ ≫ c.forward) = Line.const (x ≫ includeLeaf p) := by
  obtain ⟨c⟩ := reflected_exists (a := fun _ => x) hG (fun _ => hx)
  have h : (Line.const x).Above p (Line.const (𝟙 W)) := fun z _ =>
    congrArg (fun m => atLabel m z) hx
  let z := abstractPath (𝟙 W) (Line.const x) h (a := fun _ => x) (fun _ => (Category.id_comp _).symm)
  have g : eval z = Line.const x := eval_abstractPath _ _ h _
  refine ⟨c, z, g, ?_⟩
  rw [eval_reindex, c.action]
  exact congrArg (fun L => Line.post L (includeLeaf p)) g
end
end Examples.SmoothPathPair

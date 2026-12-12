import SquareKit.Internal.Cubical.SmoothFlatEquivalence

/-! The counit comparison for Flat paths is stationary on boxed paths. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Vertical Opposite SmoothPresentationSite
universe u
variable {K : Presheaf.Context.{u}} {A : Ordinary.{u}} {p : A ⟶ δ K} {a : Bool → (δ K ⟶ A)}
    (R : Patching (Projection.ofMap p)) {F : Composition p} (hF : F.Lawful)
    (ha : ∀ j, a j ≫ p = 𝟙 _) (e : Exchange p a)

set_option backward.isDefEq.respectTransparency false
theorem eval_at {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (z : Value (raw.obj A) X I) :
    atLabel (eval A) z = move (W := A) (X := here) z (pointTerminal.from X.unop).op (𝟙 I) := by
  unfold move atLabel eval
  rw [constant_counit A X.unop, (A.obj X).map_id]
  rfl

theorem eval_path (p : A ⟶ δ K) (a : Bool → (δ K ⟶ A)) :
    (Vertical.eval (pathIso p a).hom).post (eval A) = Vertical.eval (eval (paths p a)) := by
  apply Line.ext
  intro X I z j
  have h := Vertical.Path.eval_move (q := p) (a := a) (X := here) z j
    (pointTerminal.from X.unop).op (𝟙 I)
  rw [show Cube.comp (𝟙 I).unop j = j from @Category.id_comp Cube _ I.unop ⟨1⟩ j] at h
  change atLabel (eval A) ((toPath p a (X := X) z).eval j) =
    (atLabel (eval (paths p a)) z).eval j
  rw [eval_at, eval_at]
  have l : (toPath p a (X := X) z).eval j = (show Vertical.Path p a here I from z).eval j :=
    (move_here _ _).symm
  rw [l]
  exact h

def ap (R : Patching (Projection.ofMap p)) (hF : F.Lawful) (a : Bool → (δ K ⟶ A)) :=
  pathMap ((counit_over R hF).trans (Category.comp_id _).symm)
    (a := introEnds p a) (b := a) (fun j => (beta R hF (a j)).trans (Category.id_comp _).symm)

theorem Exchange.on_box :
    box (proj p a) ≫ e.forward ≫ ap R hF a = eval (paths p a) := by
  apply paths_ext
  · erw [Category.assoc, Category.assoc, ap, pathMap_over, Category.comp_id, e.inverse.over,
      box, source, display, leaf_over, eval_over]
  · rw [← Category.assoc, ap, pathMap_eval, e.action]
    change (Vertical.eval (pathIso p a).hom).post (box p ≫ counit R hF) = _
    rw [counit_box, eval_path]

abbrev pathsPatch := Vertical.patching R ha (Composition.homogeneous_lawful hF)
abbrev pathsLaw := Vertical.compose_lawful ha hF
abbrev pathsCounit := counit (pathsPatch R hF ha) (pathsLaw hF ha)

theorem Exchange.compatible :
    ∃ L : Line (space (proj p a)) (paths p a),
      L.Above (proj p a) (Line.const (source p a)) ∧
      L.atEnd false = e.forward ≫ ap R hF a ∧ L.atEnd true = pathsCounit R hF ha ∧
      L.reindex (box (proj p a)) = Line.const (eval (paths p a)) := by
  have h : (e.forward ≫ ap R hF a) ≫ proj p a = source p a := by
    erw [Category.assoc, ap, pathMap_over, Category.comp_id, e.inverse.over]
  exact extend_vertical (pathsPatch R hF ha) (pathsLaw hF ha) h (counit_over _ _)
    (Line.const (eval (paths p a))) (fun x _ => congrArg (fun m => atLabel m x) (eval_over (proj p a)))
    (e.on_box R hF).symm rfl

open PathStart in
theorem Exchange.inverse_compatible :
    ∃ L : Line (paths (display p) (introEnds p a)) (paths p a),
      L.Above (proj p a) (Line.const (target p a)) ∧
      L.atEnd false = e.inverse.inv ≫ pathsCounit R hF ha ∧ L.atEnd true = ap R hF a := by
  obtain ⟨L, h, s, t, _⟩ := e.compatible R hF ha
  let D := e.inverse.right.post (ap R hF a)
  let B := L.reindex e.inverse.inv
  have u : ap R hF a ≫ proj p a = target p a := by
    erw [ap, pathMap_over, Category.comp_id]
  have d : D.Above (proj p a) (Line.const (target p a)) := by
    intro X I x r
    exact (congrArg (fun m => atLabel m (e.inverse.right.val x r)) u).trans
      (e.inverse.right_over x r)
  have b : B.Above (proj p a) (Line.const ((Line.const (target p a)).atEnd false)) := by
    intro X I x r
    exact (h (atLabel e.inverse.inv x) r).trans (congrArg (fun m => atLabel m x) e.inverse.inv_over)
  have j : B.atEnd false = D.atEnd false := by
    change e.inverse.inv ≫ L.atEnd false = e.inverse.right.atEnd false ≫ ap R hF a
    rw [s, e.inverse.right_start, Category.assoc]
  have m := Composition.homogeneous_lawful (pathsLaw hF ha)
  refine ⟨changeStart D B _ d b j, above _ _ d b j m, (zero _ _ d b j m).trans ?_, (one _ _ d b j m).trans ?_⟩
  · exact congrArg (e.inverse.inv ≫ ·) t
  · change e.inverse.right.atEnd true ≫ ap R hF a = _
    rw [e.inverse.right_finish, Category.id_comp]
end SquareKit.Cubical.SmoothModes.Flat

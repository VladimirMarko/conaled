import SquareKit.Internal.Cubical.SmoothFlatEquivalence

/-! Compute on a boxed path and recover that input by the left homotopy. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Exchange
open CategoryTheory Limits IndexedTree Points Vertical
universe u
variable {K : Presheaf.Context.{u}} {A : Ordinary.{u}} {p : A ⟶ δ K} {a : Bool → (δ K ⟶ A)}
    (e : Exchange p a)

set_option backward.isDefEq.respectTransparency false in
theorem intro (z : δ K ⟶ paths p a) :
    Vertical.eval (introMap (proj p a) z ≫ e.forward) =
      (onLine (Vertical.eval z)).post (box p) := by
  rw [introMap, Category.assoc, eval_reindex, e.action]
  apply Line.ext
  intro X I x j
  exact congrArg (atLabel (box p) (X := X) (I := I))
    (move_here (P := A) (atLabel z (X := here) (I := I) x).body (Presheaf.specializeOpp I j)).symm

theorem recover_input (z : δ K ⟶ paths p a) (hz : z ≫ proj p a = 𝟙 _) :
    ∃ L : Line (δ K) (space (proj p a)), L.Above (source p a) (Line.const (𝟙 _)) ∧
      L.atEnd false = (introMap (proj p a) z ≫ e.forward) ≫ e.inverse.inv ∧
      L.atEnd true = introMap (proj p a) z := by
  let b := introMap (proj p a) z
  refine ⟨e.inverse.left.reindex b, ?_, ?_, ?_⟩
  · intro X I x j
    exact (e.inverse.left_over (atLabel b x) j).trans (congrArg (fun m => atLabel m x)
      (intro_over _ hz))
  · exact (congrArg (b ≫ ·) e.inverse.left_start).trans (Category.assoc _ _ _).symm
  · exact (congrArg (b ≫ ·) e.inverse.left_finish).trans (Category.comp_id _)

theorem reflexivity {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    (e : Exchange p (fun _ => x)) :
    ∃ z : δ K ⟶ paths p (fun _ => x), z ≫ proj p _ = 𝟙 _ ∧
      Vertical.eval z = Line.const x ∧
      Vertical.eval (introMap (proj p _) z ≫ e.forward) = Line.const (introMap p x) := by
  have h : (Line.const x).Above p (Line.const (𝟙 _)) :=
    fun z _ => congrArg (fun m => atLabel m z) hx
  have b (j : Bool) : (Line.const x).atEnd j = 𝟙 _ ≫ x := (Category.id_comp _).symm
  let z := abstractPath _ _ h (a := fun _ => x) b
  have u : Vertical.eval z = Line.const x := eval_abstractPath _ _ h b
  refine ⟨z, rfl, u, ?_⟩
  rw [e.intro, u]
  rfl
end SquareKit.Cubical.SmoothModes.Flat.Exchange

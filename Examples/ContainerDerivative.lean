import Applications.Parallel.ShapeContainer

/-! Linear plugging distinguishes positions even when the values agree. -/
namespace Examples.ContainerDerivative
open Applications.Containers Applications.Parallel

private def duplicate {X : Type} (x : (extra (power Unit)).Obj X) :
    (power Bool).Obj X := ⟨(),fun _ => x.2 none⟩

private theorem duplicate_natural {X Y : Type} (f : X → Y)
    (x : (extra (power Unit)).Obj X) :
    duplicate ((extra (power Unit)).map f x) = (power Bool).map f (duplicate x) := rfl

/-- Testing on the input positions themselves exposes the missing sibling. -/
private theorem duplicate_not_linear :
    ¬ ∃ f : Linear (extra (power Unit)) (power Bool),
      ∀ (X : Type) (x : (extra (power Unit)).Obj X), run f x = duplicate x := by
  rintro ⟨f,h⟩
  have e := congrArg (fun y : (power Bool).Obj (Option Unit) => y.2 ((f ()).2 (some ())))
    (h (Option Unit) ⟨(),id⟩)
  change (f ()).2.symm ((f ()).2 (some ())) = none at e
  exact Option.some_ne_none () (((f ()).2.symm_apply_apply (some ())).symm.trans e)

private theorem empty {X : Type} : IsEmpty ((D (power Empty)).Obj X) :=
  ⟨fun c => Empty.elim c.1.2⟩

private theorem only_choice (f : Linear (extra (power Empty)) (power Unit)) :
    ∃! h : Linear (power Empty) (D (power Unit)),
      thenMap (extend h) (plug (power Unit)) = f := by
  exact ⟨transpose _ _ f,(universal _ _).mpr rfl,fun h e => (universal f h).mp e⟩

private abbrev pair := Shape.prod .leaf .leaf
private abbrev first : Dissection.Cut pair Nat Nat := .inl ((),7)
private abbrev second : Dissection.Cut pair Nat Nat := .inr (7,())

private theorem equal_data :
    fill (ShapeContainer.diagonal pair Nat first) 7 =
      fill (ShapeContainer.diagonal pair Nat second) 7 ∧
    ShapeContainer.diagonal pair Nat first ≠ ShapeContainer.diagonal pair Nat second := by
  constructor
  · rw [← ShapeContainer.fill_diagonal, ← ShapeContainer.fill_diagonal]
    rfl
  · exact (ShapeContainer.diagonal pair Nat).injective.ne (by intro h; cases h)

private theorem empty_factor :
    fill (product Empty Unit Nat (.inr (Empty.elim,⟨(),fun z => (z.2 rfl).elim⟩))) 3
      (.inr ()) = 3 := by
  rw [fill_right, Sum.elim_inr]
  exact at_hole _ _

end Examples.ContainerDerivative

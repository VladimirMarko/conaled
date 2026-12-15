import SquareKit.DependentTheoryMaps.Site

/-! Free uses with identical labels may have different substitution origins. -/
namespace Examples.ScopedSites
open SquareKit.DependentTheoryMaps
open SquareKit.DependentTheoryMaps.Positions

namespace Indices
open SquareKit.DependentTheoryMaps.Occurrences

variable {A B : Type}

private theorem skip_equal (a : A) : (split a [a,a] (.inr (.inl ⟨rfl⟩))).val = ([a],[]) := rfl

/-- Empty images cannot supply a selected site. -/
private theorem empty_image (b : B) (x : A) (c : Origin (fun _ => []) b [x]) : False := by
  rcases c with h|h <;> cases h

private def binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩
private def twice : Expr binary Unit := .app () fun _ => .var (.inr ())
private def labels : Labels binary Nat := fun _ _ => 7

private theorem repeated_uses : uses labels 0 (Expr.subst (fun _ => twice) twice) =
    [((),7), ((),7), ((),7), ((),7)] := by rfl

private theorem hidden_locals : uses labels 0 (.app () fun _ => .var (.inl ⟨0, by decide +revert⟩) : Expr binary Unit) = [] := by rfl

private theorem inherited_label : uses labels 0 (Expr.subst (fun x => .var x) twice) =
    [((),7), ((),7)] := by rfl

/-- The third equal output came from the first use at the second site. -/
private theorem third_origin : (flatten (fun _ : Unit => [7,7]) 7 [(),()]).toFun
    (.inr (.inr (.inl ⟨rfl⟩))) = .inr (.inl (.inl ⟨rfl⟩)) := rfl

private theorem image_index : Nonempty (Slot ((), 7) (uses labels 0 (Expr.subst (fun _ => twice) twice))) :=
  ⟨(substitution labels 0 twice (fun _ => twice) ((), 7)).invFun
    (.inr (.inl (.inl ⟨rfl⟩)))⟩

end Indices

namespace Edits
open SquareKit.DependentTheoryMaps.Site

private abbrev binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩

private def children (a b : Bool) (i : Fin 2) : Expr binary (Fin 1 ⊕ Bool) :=
  .var (.inr (if i.val = 0 then a else b))

private def pair (a b : Bool) : Expr binary Bool := .app () (children a b)

private def second : Site binary (pair false false) false :=
  .child (S := binary) (s := ()) (xs := children false false) 1 (.here (Sum.inr false))

private theorem second_only : second.edit true = pair false true := by
  apply congrArg (Expr.app (S := binary) (V := Bool) ())
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private def labels : Labels binary Nat := fun _ _ => 7

private theorem third_at_split : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  obtain ⟨p,hp⟩ := locate (t := Expr.subst (fun _ => pair false false) (pair false false))
    (x := false) labels 0 7 [(false,7),(false,7)] [(false,7)] rfl
  exact ⟨p,hp true⟩

private theorem merging_names : (second.rename (fun _ => ())).edit () =
    Expr.rename (fun _ => ()) (second.edit true) :=
  second.natural (fun _ => ()) true

private theorem fixed_neighbors : ∃ l b u, uses labels 0 (pair false false) = l ++ (false,b) :: u ∧
    uses labels 0 (second.edit true) = l ++ (true,b) :: u := by
  obtain ⟨l,b,u,h,k⟩ := second.uses_edit labels 0
  exact ⟨l,b,u,h,k true⟩

/-- Find the origin of the third output and edit via that origin. -/
private theorem third_via_origin : ∃ p : Site binary (Expr.subst (fun _ => pair false false) (pair false false)) false,
    uses labels 0 (p.edit true) = [(false,7),(false,7),(true,7),(false,7)] := by
  let t := pair false false
  let σ := fun _ : Bool => t
  let j : Occurrences.Slot (false,7) (uses labels 0 (Expr.subst σ t)) :=
    .inr (.inr (.inl ⟨rfl⟩))
  have h := edit_origin (t := t) labels 0 σ false 7
    ((Occurrences.substitution labels 0 t σ (false,7)).toFun j)
  dsimp only at h
  rw [Equiv.left_inv] at h
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp true⟩

end Edits
end Examples.ScopedSites

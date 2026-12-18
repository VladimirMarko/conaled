import Applications.Languages.LeadingHole

/-! Same letter twice, unequal successive letters, and a nullable ambiguity. -/
namespace Examples.LeadingHole
open LanguageWitnesses LanguageWitnesses.Boundary
open Convolution.WordDecomposition

example : IsEmpty (Leading false []) := ⟨fun p => Fin.elim0 p.pos.1⟩

example : IsEmpty (Leading false [true,false]) := by
  refine ⟨fun p => ?_⟩
  exact (by decide : true ≠ false) (List.cons.inj p.word).1

def either : Occurrence false [false,false] ≃ Fin 2 where
  toFun i := i.1
  invFun i := ⟨i, (by decide : ∀ j : Fin 2, [false,false].get j = false) i⟩
  left_inv _ := rfl
  right_inv _ := rfl

def only : Leading false [false,false] ≃ Unit where
  toFun _ := ()
  invFun _ := head false [false]
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

example :
    let i := either.symm 1
    List.ofFn (Applications.Containers.fill (hole i) false) = [false,false] ∧
    List.ofFn (Applications.Containers.fill (hole (only.symm ()).pos) true) = [true,false] :=
  ⟨reconstruct _, replace _ _⟩

example : Nonempty (Residual (Residual (atom true) true) false []) → False := by
  rintro ⟨p⟩
  have h := twice (atom true) true false [] p
  exact (by decide : [true,false] ≠ [true]) h.proof

def pair : LanguageWitnesses.Language Bool := fun w => Evidence (w = [false,true])

example : Nonempty (Residual (Residual pair false) true []) ∧
    IsEmpty (Residual (Residual pair true) false []) :=
  ⟨⟨(twice pair false true []).symm ⟨rfl⟩⟩,
    ⟨fun p => (by decide : true ≠ false) (List.cons.inj (twice pair true false [] p).proof).1⟩⟩

/-- Either tag is legal on the nullable left, and it can also consume. -/
abbrev left : LanguageWitnesses.Language Bool := fun _ => Bool × PUnit
abbrev right : LanguageWitnesses.Language Bool := fun _ => PUnit

def tagged : Parser (Concat left right) :=
  .concat (.scale (.yes false) .universal) .universal

noncomputable def nullableChoice (b : Bool) : Residual (Concat left right) true [] :=
  (Boundary.split left right true []).symm
    (.inl ((b,⟨⟩),(consume right true []).symm ⟨⟩))

example : nullableChoice true ≠ nullableChoice false := by
  intro h
  have e := congrArg (Boundary.split left right true []) h
  simp [nullableChoice] at e

example : ((tagged.derive true).parse []).test = true :=
  (parser tagged true []).mpr ⟨nullableChoice false⟩

/-- The two possible splits each contribute both tags. -/
theorem four :
    letI := concatFintype left right [true]
    (∑ c : Concat left right [true], weight (P := left) (Q := right)
      (fun _ _ => (1:ℕ)) (fun _ _ => 1) c) = 4 := by
  rw [weighted (P := left) (Q := right) _ _ true []]
  change _ + Convolution.convolution _ _ [] = _
  rw [Convolution.convolution]
  simp [series, Convolution.derivative, left, right]

/-- The native decision chooses a single witness, preferring nullable and false. -/
example : (tagged.derive true).parse [] =
    Decision.yes (consume _ _ _ (nullableChoice false)) := rfl

example {R : Type} [Mul R] (p : Bool → R) (q : R) (b : Bool) :
    weight (P := left) (Q := right) (fun _ x => p x.1) (fun _ _ => q)
      (consume _ _ _ (nullableChoice b)) = p b * q := by
  rw [split_weight]
  simp only [nullableChoice, Equiv.apply_symm_apply]
  rfl

example {R : Type} [Semiring R] (f g : Convolution.Series Bool R) :
    Convolution.derivative true (f*g) [] =
      f [] * g [true] + f [true] * g [] := by
  rw [series_rule]
  rfl

end Examples.LeadingHole

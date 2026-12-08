import Examples.RelationalRealization

namespace RealizationAuthorTrial.RC

open CategoricalCompiler Relational IntervalAnalysis
open SquareKit.ExecutableRealization (Realization)
open SquareKit.RelationalRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def chooseMeaning {α : Type} (x : α) : α :=
  Classical.choose (show ∃ y, y = x from ⟨x, rfl⟩)

@[simp] theorem chooseMeaning_eq {α : Type} (x : α) : chooseMeaning x = x :=
  Classical.choose_spec (show ∃ y, y = x from ⟨x, rfl⟩)

abbrev functionRep := exponential representation representation
abbrev higherRep := exponential functionRep functionRep

/-- The remaining context is arbitrary; the newest captured variable is c. -/
def source {Γ : Ctx} :
    Term HigherOrder.Prim (.base :: Γ)
      (.arr (.arr .base .base) (.arr .base .base)) :=
  .lam (.lam (.prim .add (.pair
    (.app (.var (.there .here))
      (.prim .add (.pair (.var .here) (.var (.there (.there .here))))))
    (.app (.var (.there .here)) (.var .here)))))

theorem source_meaning {Γ : Ctx} (ρ : Val ℚ (context Γ))
    (c : ℚ) (f : ℚ → ℚ) (x : ℚ) :
    eval HigherOrder.meaning (source (Γ := Γ)) (ρ, c) f x =
      f (x + c) + f x := rfl

noncomputable def model {Γ a} (t : Term HigherOrder.Prim Γ a) :
    RelSquare (STLCRelations.object representation (context Γ))
      (STLCRelations.object representation a) where
  impl := (HigherOrder.compile t).impl
  spec ρ := chooseMeaning (eval HigherOrder.meaning t ρ)
  preserves h := by simpa using HigherOrder.compile_contains t h

def selected {Γ a} (t : Term HigherOrder.Prim Γ a) :
    Top (STLCRelations.object representation (context Γ))
      (STLCRelations.object representation a) :=
  ofMaps (HigherOrder.compile t).impl
    (Erased.mk (fun ρ => chooseMeaning (eval HigherOrder.meaning t ρ)))
    (by intro r s h; simpa using HigherOrder.compile_contains t h)

theorem selected_recover {Γ a} (t : Term HigherOrder.Prim Γ a) :
    (selected t).recover = model t := by
  simp only [selected, ofMaps, Realization.recover, Erased.out_mk]
  rfl

theorem model_eq_compiler {Γ a} (t : Term HigherOrder.Prim Γ a) :
    model t = HigherOrder.compile t :=
  RelSquare.ext (fun _ => rfl) (fun _ => chooseMeaning_eq _)

theorem selected_value {Γ a} (t : Term HigherOrder.Prim Γ a) :
    (selected t).value = (HigherOrder.compile t).impl := rfl

theorem selected_preserves {Γ a} (t : Term HigherOrder.Prim Γ a)
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (h : (STLCRelations.encoding representation (context Γ)).Rel box ρ) :
    (STLCRelations.encoding representation a).Rel ((selected t).value box)
      (eval HigherOrder.meaning t ρ) := by
  have hp := preserves (selected t) h
  rw [selected_recover, model_eq_compiler] at hp
  exact hp

def captured {Γ : Ctx} :
    Top (STLCRelations.object representation (context (.base :: Γ))) higherRep :=
  selected (source (Γ := Γ))

theorem captured_contains {Γ : Ctx}
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (hρ : (STLCRelations.encoding representation (context Γ)).Rel box ρ)
    {F : Interval → Interval} {f : ℚ → ℚ}
    (hf : HigherOrder.RepresentsFunction F f)
    {C I : Interval} {c x : ℚ} (hc : Contains C c) (hx : Contains I x) :
    Contains ((captured (Γ := Γ)).value (box, C) F I) (f (x + c) + f x) := by
  exact selected_preserves (source (Γ := Γ))
    (box := (box, C)) (ρ := (ρ, c)) ⟨hρ, hc⟩ hf hx

/-- Equality of the entire square includes semantic inputs unrelated to a box. -/
theorem captured_recover {Γ : Ctx} :
    (captured (Γ := Γ)).recover = HigherOrder.compile (source (Γ := Γ)) := by
  rw [captured, selected_recover, model_eq_compiler]

theorem captured_semantics {Γ : Ctx} (ρ : Val ℚ (context Γ)) (c : ℚ)
    (f : ℚ → ℚ) (x : ℚ) :
    (captured (Γ := Γ)).recover.spec (ρ, c) f x = f (x + c) + f x := by
  rw [captured_recover]
  rfl

theorem reversed_empty (x : ℚ) : ¬ Contains (⟨2, 1⟩ : Interval) x := by
  intro h
  have hlo : (2 : ℚ) ≤ x := h.1
  have hhi : x ≤ (1 : ℚ) := h.2
  linarith

theorem no_exact_decoder : ¬ ∃ decode : Interval → ℚ,
    ∀ I x, Contains I x → decode I = x :=
  IntervalAnalysis.RealizationExamples.no_exact_decoder

theorem no_full_witness_recovery :
    ¬ ∃ restore : Interval → (witness representation).R,
      ∀ w, restore w.val.1 = w :=
  IntervalAnalysis.RealizationExamples.no_full_witness_recovery

def fullWitnessNeg (w : (witness representation).R) : (witness representation).R :=
  (witnessSquare negSquare).impl w

theorem fullWitnessNeg_semantic (w : (witness representation).R) :
    (fullWitnessNeg w).val.2 = -w.val.2 := rfl

theorem retained_semantic (w : (witness representation).R) :
    (retainWitness w).recover.val.2 = w.val.2 := by
  simp [retainWitness, Realization.recover]

def squareArgumentModel : RelSquare higherRep functionRep where
  impl H := H ((HigherOrder.compile HigherOrder.squareFunction).impl ())
  spec h := h (fun x => x * x)
  preserves hh := hh (fun hx => HigherOrder.squareFunction_contains hx)

def squareArgument : Top higherRep functionRep :=
  ofMaps (fun H => H ((HigherOrder.compile HigherOrder.squareFunction).impl ()))
    (Erased.mk (fun h => chooseMeaning (h (fun x : ℚ => x * x))))
    (by
      intro H h hh I x hx
      simpa using hh (show HigherOrder.RepresentsFunction
        ((HigherOrder.compile HigherOrder.squareFunction).impl ()) (fun x => x * x)
        from fun hi => HigherOrder.squareFunction_contains hi) hx)

theorem squareArgument_recover : squareArgument.recover = squareArgumentModel := by
  apply RelSquare.ext
  · intro H
    simp [squareArgument, ofMaps, Realization.recover, squareArgumentModel]
  · intro h
    simp [squareArgument, ofMaps, Realization.recover, squareArgumentModel]

def negateOutputModel : RelSquare functionRep functionRep where
  impl F I := neg (F I)
  spec f x := -(f x)
  preserves := by intro F f hf I x hx; exact neg_contains (hf hx)

def negateOutput : Top functionRep functionRep :=
  ofMaps (fun F I => neg (F I))
    (Erased.mk (fun f x => chooseMeaning (-(f x))))
    (by intro F f hf I x hx; simpa using neg_contains (hf hx))

theorem negateOutput_recover : negateOutput.recover = negateOutputModel := by
  apply RelSquare.ext
  · intro F
    simp [negateOutput, ofMaps, Realization.recover, negateOutputModel]
  · intro f
    funext x
    simp [negateOutput, ofMaps, Realization.recover, negateOutputModel]

def withSquare {Γ : Ctx} :
    Top (STLCRelations.object representation (context (.base :: Γ))) functionRep :=
  horizontal squareArgument (captured (Γ := Γ))

def observed {Γ : Ctx} :
    Top (STLCRelations.object representation (context (.base :: Γ))) functionRep :=
  horizontal negateOutput (withSquare (Γ := Γ))

theorem withSquare_recover {Γ : Ctx} :
    (withSquare (Γ := Γ)).recover =
      Relational.compose squareArgumentModel (HigherOrder.compile (source (Γ := Γ))) := by
  calc
    _ = Relational.compose squareArgument.recover (captured (Γ := Γ)).recover :=
      recover_horizontal squareArgument (captured (Γ := Γ))
    _ = _ := by rw [squareArgument_recover, captured_recover (Γ := Γ)]

theorem observed_recover {Γ : Ctx} :
    (observed (Γ := Γ)).recover =
      Relational.compose negateOutputModel
        (Relational.compose squareArgumentModel
          (HigherOrder.compile (source (Γ := Γ)))) := by
  calc
    _ = Relational.compose negateOutput.recover (withSquare (Γ := Γ)).recover :=
      recover_horizontal negateOutput (withSquare (Γ := Γ))
    _ = _ := by rw [negateOutput_recover, withSquare_recover (Γ := Γ)]

theorem withSquare_semantics {Γ : Ctx} (ρ : Val ℚ (context Γ)) (c x : ℚ) :
    (withSquare (Γ := Γ)).recover.spec (ρ, c) x = (x + c) * (x + c) + x * x := by
  rw [withSquare_recover]
  rfl

theorem observed_semantics {Γ : Ctx} (ρ : Val ℚ (context Γ)) (c x : ℚ) :
    (observed (Γ := Γ)).recover.spec (ρ, c) x = -((x + c) * (x + c) + x * x) := by
  rw [observed_recover]
  rfl

theorem withSquare_contains {Γ : Ctx}
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (hρ : (STLCRelations.encoding representation (context Γ)).Rel box ρ)
    {C I : Interval} {c x : ℚ} (hc : Contains C c) (hx : Contains I x) :
    Contains ((withSquare (Γ := Γ)).value (box, C) I) ((x + c) * (x + c) + x * x) := by
  have hp := preserves (withSquare (Γ := Γ))
    (r := (box, C)) (s := (ρ, c)) ⟨hρ, hc⟩ hx
  rw [withSquare_semantics (Γ := Γ) ρ c x] at hp
  exact hp

theorem observed_contains {Γ : Ctx}
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (hρ : (STLCRelations.encoding representation (context Γ)).Rel box ρ)
    {C I : Interval} {c x : ℚ} (hc : Contains C c) (hx : Contains I x) :
    Contains ((observed (Γ := Γ)).value (box, C) I) (-((x + c) * (x + c) + x * x)) := by
  have hp := preserves (observed (Γ := Γ))
    (r := (box, C)) (s := (ρ, c)) ⟨hρ, hc⟩ hx
  rw [observed_semantics (Γ := Γ) ρ c x] at hp
  exact hp

def runSquare (C I : Interval) : Interval :=
  (withSquare (Γ := [])).value ((), C) I

def runNegSquare (C I : Interval) : Interval :=
  (observed (Γ := [])).value ((), C) I

theorem runSquare_eq_compiler (C I : Interval) :
    runSquare C I =
      (HigherOrder.compile (source (Γ := []))).impl ((), C)
        ((HigherOrder.compile HigherOrder.squareFunction).impl ()) I := rfl

theorem runNegSquare_eq (C I : Interval) :
    runNegSquare C I = neg (runSquare C I) := rfl

example : runSquare ⟨1, 2⟩ ⟨0, 1⟩ = ⟨1, 10⟩ := by
  change add (mul (add ⟨0, 1⟩ ⟨1, 2⟩) (add ⟨0, 1⟩ ⟨1, 2⟩))
    (mul ⟨0, 1⟩ ⟨0, 1⟩) = _
  norm_num [add, mul]

example : runSquare ⟨0, 0⟩ ⟨2, 2⟩ = ⟨8, 8⟩ := by
  change add (mul (add ⟨2, 2⟩ ⟨0, 0⟩) (add ⟨2, 2⟩ ⟨0, 0⟩))
    (mul ⟨2, 2⟩ ⟨2, 2⟩) = _
  norm_num [add, mul]

#guard runSquare ⟨1, 2⟩ ⟨0, 1⟩ == ⟨1, 10⟩
#guard runSquare ⟨0, 0⟩ ⟨2, 2⟩ == ⟨8, 8⟩
#guard runNegSquare ⟨1, 2⟩ ⟨0, 1⟩ == ⟨-10, -1⟩
#guard runNegSquare ⟨0, 0⟩ ⟨2, 2⟩ == ⟨-8, -8⟩

end RealizationAuthorTrial.RC

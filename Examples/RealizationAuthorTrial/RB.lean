import Applications.Intervals.HigherOrder

namespace RealizationAuthorTrial.RB

open CategoricalCompiler Relational IntervalAnalysis

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def chosen {α : Type} (x : α) : α :=
  Classical.choose (show ∃ y, y = x from ⟨x, rfl⟩)

@[simp] theorem chosen_eq {α : Type} (x : α) : chosen x = x :=
  Classical.choose_spec (show ∃ y, y = x from ⟨x, rfl⟩)

/-- Retain both maps, including the semantic map on unrelated inputs. -/
noncomputable def model {Γ a} (t : Term HigherOrder.Prim Γ a) :
    RelSquare (STLCRelations.object representation (context Γ))
      (STLCRelations.object representation a) where
  impl := (HigherOrder.compile t).impl
  spec ρ := chosen (eval HigherOrder.meaning t ρ)
  preserves h := by simpa using HigherOrder.compile_contains t h

theorem model_eq_original {Γ a} (t : Term HigherOrder.Prim Γ a) :
    model t = HigherOrder.compile t :=
  RelSquare.ext (fun _ => rfl) (fun _ => chosen_eq _)

theorem model_preserves {Γ a} (t : Term HigherOrder.Prim Γ a)
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (h : (STLCRelations.encoding representation (context Γ)).Rel box ρ) :
    (STLCRelations.encoding representation a).Rel ((model t).impl box)
      (eval HigherOrder.meaning t ρ) := by
  rw [model_eq_original]
  exact HigherOrder.compile_contains t h

/-- The head of the open environment supplies c; the tail remains arbitrary. -/
def source {Γ : List Ty} :
    Term HigherOrder.Prim (.base :: Γ)
      (.arr (.arr .base .base) (.arr .base .base)) :=
  .lam (.lam (.prim .add (.pair
    (.app (.var (.there .here))
      (.prim .add (.pair (.var .here) (.var (.there (.there .here))))))
    (.app (.var (.there .here)) (.var .here)))))

theorem source_meaning {Γ : List Ty} (ρ : Val ℚ (context (.base :: Γ)))
    (f : ℚ → ℚ) (x : ℚ) :
    eval HigherOrder.meaning source ρ f x = f (x + ρ.2) + f x := rfl

theorem source_contains {Γ : List Ty}
    {box : (STLCRelations.encoding representation (context (.base :: Γ))).R}
    {ρ : Val ℚ (context (.base :: Γ))}
    (h : (STLCRelations.encoding representation (context (.base :: Γ))).Rel box ρ)
    {F : Interval → Interval} {f : ℚ → ℚ}
    (hf : HigherOrder.RepresentsFunction F f)
    {I : Interval} {x : ℚ} (hx : Contains I x) :
    Contains ((HigherOrder.compile source).impl box F I) (f (x + ρ.2) + f x) :=
  HigherOrder.compile_contains source h hf hx

def run (C : Interval) (F : Interval → Interval) (I : Interval) : Interval :=
  (HigherOrder.compile (source (Γ := []))).impl ((), C) F I

theorem run_contains {C I : Interval} {c x : ℚ}
    {F : Interval → Interval} {f : ℚ → ℚ}
    (hf : HigherOrder.RepresentsFunction F f)
    (hc : Contains C c) (hx : Contains I x) :
    Contains (run C F I) (f (x + c) + f x) :=
  source_contains (Γ := []) (box := ((), C)) (ρ := ((), c)) ⟨True.intro, hc⟩ hf hx

theorem runtime_edge :
    (fun C F I => (model (source (Γ := []))).impl ((), C) F I) = run := rfl

abbrev functionRep := exponential representation representation
abbrev higherRep := exponential functionRep functionRep
abbrev captureRep := STLCRelations.object representation (context [.base])

def squareRuntime : Interval → Interval :=
  (HigherOrder.compile HigherOrder.squareFunction).impl ()

theorem square_represents :
    HigherOrder.RepresentsFunction squareRuntime (fun x => x * x) :=
  fun h => HigherOrder.squareFunction_contains h

/-- Apply the higher-order result to the existing compiled square function. -/
def supplySquare : RelSquare higherRep functionRep where
  impl H := H squareRuntime
  spec H := H (fun x => x * x)
  preserves h := h square_represents

noncomputable def squareModel : RelSquare captureRep functionRep :=
  compose supplySquare (model (source (Γ := [])))

def squareDirect : RelSquare captureRep functionRep :=
  compose supplySquare (HigherOrder.compile (source (Γ := [])))

theorem square_model_recovery : squareModel = squareDirect := by
  unfold squareModel squareDirect
  rw [model_eq_original]

noncomputable def observedModel :
    RelSquare (product captureRep representation) representation :=
  compose negSquare (uncurry squareModel)

def observedDirect : RelSquare (product captureRep representation) representation :=
  compose negSquare (uncurry squareDirect)

theorem observed_model_recovery : observedModel = observedDirect := by
  unfold observedModel observedDirect
  rw [square_model_recovery]

def runSquare (C I : Interval) : Interval := squareDirect.impl ((), C) I
def runObserved (C I : Interval) : Interval := observedDirect.impl (((), C), I)

theorem square_runtime_edge (C I : Interval) :
    runSquare C I = run C squareRuntime I := rfl

theorem observed_runtime_edge (C I : Interval) :
    runObserved C I = neg (runSquare C I) := rfl

theorem square_model_semantics (ρ : captureRep.S) (x : ℚ) :
    squareModel.spec ρ x = (x + ρ.2) * (x + ρ.2) + x * x := by
  rw [square_model_recovery]
  rfl

theorem observed_model_semantics (ρ : captureRep.S) (x : ℚ) :
    observedModel.spec (ρ, x) = -((x + ρ.2) * (x + ρ.2) + x * x) := by
  rw [observed_model_recovery]
  rfl

theorem square_contains {C I : Interval} {c x : ℚ}
    (hc : Contains C c) (hx : Contains I x) :
    Contains (runSquare C I) ((x + c) * (x + c) + x * x) :=
  run_contains square_represents hc hx

theorem observed_contains {C I : Interval} {c x : ℚ}
    (hc : Contains C c) (hx : Contains I x) :
    Contains (runObserved C I) (-((x + c) * (x + c) + x * x)) :=
  neg_contains (square_contains hc hx)

theorem witness_composition :
    witnessSquare observedModel =
      Squares.compose (witnessSquare negSquare) (witnessSquare (uncurry squareModel)) :=
  witness_compose negSquare (uncurry squareModel)

theorem reversed_bounds_empty (x : ℚ) : ¬ Contains (⟨2, 1⟩ : Interval) x := by
  intro h
  have := h.1.trans h.2
  norm_num at this

/-- The complete map still has its specified value outside a restricted relation. -/
def emptyCapture : RelRep :=
  ⟨captureRep.R, captureRep.S, fun _ _ => False⟩

noncomputable def emptyModel : RelSquare emptyCapture functionRep where
  impl := squareModel.impl
  spec := squareModel.spec
  preserves h := False.elim h

theorem empty_model_semantics (ρ : captureRep.S) (x : ℚ) :
    emptyModel.spec ρ x = (x + ρ.2) * (x + ρ.2) + x * x :=
  square_model_semantics ρ x

def fullWitnessNeg (w : (witness representation).R) : (witness representation).R :=
  (witnessSquare negSquare).impl w

theorem full_witness_point (w : (witness representation).R) :
    (fullWitnessNeg w).val.2 = -w.val.2 := rfl

theorem first_result : runSquare ⟨1, 2⟩ ⟨0, 1⟩ = ⟨1, 10⟩ := by
  change add (mul (add ⟨0, 1⟩ ⟨1, 2⟩) (add ⟨0, 1⟩ ⟨1, 2⟩))
    (mul ⟨0, 1⟩ ⟨0, 1⟩) = _
  norm_num [add, mul]

theorem second_result : runSquare ⟨0, 0⟩ ⟨2, 2⟩ = ⟨8, 8⟩ := by
  change add (mul (add ⟨2, 2⟩ ⟨0, 0⟩) (add ⟨2, 2⟩ ⟨0, 0⟩))
    (mul ⟨2, 2⟩ ⟨2, 2⟩) = _
  norm_num [add, mul]

theorem first_observation : runObserved ⟨1, 2⟩ ⟨0, 1⟩ = ⟨-10, -1⟩ := by
  rw [observed_runtime_edge, first_result]
  norm_num [neg]

theorem second_observation : runObserved ⟨0, 0⟩ ⟨2, 2⟩ = ⟨-8, -8⟩ := by
  rw [observed_runtime_edge, second_result]
  norm_num [neg]

end RealizationAuthorTrial.RB

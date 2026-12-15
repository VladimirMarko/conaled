import Applications.Parallel.ScanDerivative

/-! Recursive positions see recipe choices even when the siblings agree. -/
namespace Examples.ScanDerivative
open Applications.Parallel Applications.Parallel.ScanDerivative
open Applications.Containers

private theorem empty_root : Path.Valid roll .empty [] := .root _

private theorem no_step {t : ScanPlan} (h : t = .empty ∨ t = .leaf)
    (a : recipe.Idx) (ps : List recipe.Idx) : ¬ Path.Valid roll t (a :: ps) := by
  intro v
  cases v with
  | child s y p _ =>
    cases s <;> cases p <;> cases h <;> contradiction

private theorem same_siblings :
    (positions ([.prodLeft .leaf],.leaf)).1.1 = (positions ([.prodRight .leaf],.leaf)).1.1 ∧
    (positions ([.prodLeft .leaf],.leaf)).1.2 ≠ (positions ([.prodRight .leaf],.leaf)).1.2 := by
  rw [positions_plan, positions_plan]
  constructor
  · rfl
  · intro h
    have e : (⟨.prod,false⟩ : recipe.Idx) = ⟨.prod,true⟩ := (List.cons.inj h).1
    cases e

private def outer := ScanSearch.Frame.prodLeft .leaf
private def inner := ScanSearch.Frame.compInner .leaf

private theorem order :
    (positions ([outer,inner],.empty)).1.1 = .prod (.comp .leaf .empty) .leaf ∧
    (positions ([inner,outer],.empty)).1.1 = .comp .leaf (.prod .empty .leaf) := by
  rw [positions_plan,positions_plan]
  exact ⟨rfl,rfl⟩

private theorem allowed :
    [outer,inner] ∈ ScanSearch.contexts [inner,outer] 2 ∧
    [outer,inner] ∉ ScanSearch.contexts [inner,outer] 1 ∧
    [outer,inner] ∉ ScanSearch.contexts [outer] 2 := by decide

end Examples.ScanDerivative

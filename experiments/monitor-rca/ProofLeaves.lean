import LKContexts

/-! Restricted LK introductions for the two proof leaves. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev Sentence := SecondOrder.Sentence ℒₒᵣ
abbrev Checked (p : Sentence) := TheoryRestrictedComprehension.Proof Deduction.rca₀Calculus p

/-- Both the number and set parameters occur in the induction matrix. -/
def matrix (b : Bool) : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 2 :=
  let m := SecondOrder.Semiformula.bvar 0 #0
  let p := ltFormula #0 #1
  if b then m ⋏ p else m ⋎ p

def scheme (b : Bool) : Sentence := Deduction.closure 1 1 (Deduction.indBody (matrix b))

theorem scheme_mem (b : Bool) : scheme b ∈ Deduction.rca₀Calculus.theory := by
  refine Or.inl (Or.inr ⟨1, 1, matrix b, ?_, rfl⟩)
  cases b <;> simp [matrix, FormulaClass.Mem]
  · exact .bounded _ _ (.or (.bvar _ _) (.rel _ _))
  · exact .bounded _ _ (.and (.bvar _ _) (.rel _ _))

def pair : Sentence :=
  ∀¹ ∀¹ ∃² (SecondOrder.Semiformula.bvar 0 #1 ⋏ SecondOrder.Semiformula.bvar 0 #0)

def ctx (b : Bool) : Q := ⦃∼emb (scheme b)⦄

def identity (b : Bool) : D (ctx b + ⦃emb (scheme b)⦄) := by
  rw [add_comm]
  exact ⟨.identity, .identity⟩

/-- The second witness actually inspects its argument. -/
def witness (b : Bool) : F 0 1 :=
  if b then (ltFormula #0 #0 ⋎ ∼ltFormula #0 #0) else ⊤

theorem bounded (b : Bool) : Deduction.rca₀Calculus.comprehension (witness b) := by
  change (𝚺⁰ 0).Mem _
  cases b <;> simp [witness, FormulaClass.Mem]
  · exact .bounded _ _ .verum
  · exact .bounded _ _ (.or (.rel _ _) (.nrel _ _))

def atName (t : Semiterm ℒₒᵣ ℕ 0) (b : Bool) :
    D (0 + ⦃(SecondOrder.Semiformula.bvar 0 t : F 1 0)/⟦witness b⟧⦄) := by
  cases b
  · simp [witness]
    exact ⟨.verum, .verum⟩
  · let p : P := ltFormula t t
    have e : ((SecondOrder.Semiformula.bvar 0 t : F 1 0)/⟦witness true⟧) = (p ⋎ ∼p) := by
      simp [witness, p, ltFormula, SecondOrder.Semiformula.rew_rel,
        SecondOrder.Semiformula.rew_nrel]
      funext i
      cases i using Fin.cases
      · rfl
      · rename_i j
        rw [Subsingleton.elim j 0]
        rfl
    rw [e]
    have id : D (0 + ⦃p, ∼p⦄) := by
      rw [zero_add]
      exact ⟨.identity, .identity⟩
    exact ⟨.or id.val, .or id.property⟩

def members (x y : Semiterm ℒₒᵣ ℕ 0) : F 1 0 :=
  SecondOrder.Semiformula.bvar 0 x ⋏ SecondOrder.Semiformula.bvar 0 y

def introduce (x y : Semiterm ℒₒᵣ ℕ 0) (b : Bool) : D (0 + ⦃∃² members x y⦄) := by
  let d := atName x b
  let e := atName y b
  have a : D (0 + ⦃(members x y)/⟦witness b⟧⦄) :=
    ⟨.and d.val e.val, .and d.property e.property⟩
  exact ⟨.exs₂ (φ := members x y) (ψ := witness b) a.val, .exs₂ a.property (bounded b)⟩

def generalizeBoth (b : Bool) : D (0 + ⦃emb pair⦄) := by
  let r : F 0 2 :=
    ∃² (SecondOrder.Semiformula.bvar 0 #1 ⋏ SecondOrder.Semiformula.bvar 0 #0)
  have e : emb pair = ∀¹ ∀¹ r := by rfl
  rw [e]
  let s : F 0 1 :=
    ∃² (SecondOrder.Semiformula.bvar 0 (&0) ⋏ SecondOrder.Semiformula.bvar 0 #0)
  have d : D (SecondOrder.LK.Sequent.shift₀ 0 + ⦃(∀¹ r).free₀⦄) := by
    change D (SecondOrder.LK.Sequent.shift₀ 0 + ⦃∀¹ s⦄)
    have a : D (SecondOrder.LK.Sequent.shift₀ (SecondOrder.LK.Sequent.shift₀ 0) + ⦃s.free₀⦄) := by
      rw [SecondOrder.LK.Sequent.shift₀_zero, SecondOrder.LK.Sequent.shift₀_zero]
      exact introduce (&1) (&0) b
    exact ⟨.all₁ a.val, .all₁ a.property⟩
  exact ⟨.all₁ d.val, .all₁ d.property⟩

end ReverseMath.Monitor.Restricted.File

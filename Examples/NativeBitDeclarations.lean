import Examples.NativeBitSplitRules

/-! Check the shared declaration fragment through its operation map. The
same proofs apply to both choices of binding syntax. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open DependentPairDeclarations

variable (F : Family) {S : Signature} (M : Algebra S D) (L : OperationMap signature S)

structure Realizes : Prop where
  types : M.IsType = IsType
  membership : M.Has = Has
  symbols : ∀ {V : Type} (ρ : V → D) (sym : Declaration)
    (a : (i : Fin sym.bindings.length) → Expr S (Fin (sym.bindings.get i) ⊕ V)),
    M.eval ρ (L.operation sym a) =
      declaration F sym (fun i xs => M.eval (Sum.elim xs ρ) (a i))

namespace Realizes
variable {F M L} (h : Realizes F M L)
include h

theorem rules (r : DependentPairDeclarations.Rule S) : M.Sound (r.schema L) := by
  intro hs
  cases r <;> simp only [DependentPairDeclarations.Rule.schema, Algebra.Valid, Judgment.term,
    Judgment.type, Algebra.Holds, Terms.N, Terms.C, Terms.B, Terms.s, Terms.d, Terms.t, Terms.u,
    h.types, h.membership, h.symbols] at hs ⊢ <;> intro ρ g
  case N | B | C => trivial
  case s | d | u => rfl
  case t Γ m =>
    simp only [declaration, Fin.cases_zero, zero, Algebra.rename, h.symbols]
    exact ⟨rfl, F.member _⟩

theorem congruences (r : Congruence S) : M.Sound (r.schema L) := by
  intro hs
  cases r <;> simp only [Congruence.schema, Algebra.Valid, Judgment.termEq,
    Judgment.typeEq, Algebra.Holds, Terms.N, Terms.C, Terms.B, Terms.s, Terms.d, Terms.t,
    Terms.u, h.types, h.membership, h.symbols] at hs ⊢ <;> intro ρ g
  case C => exact ⟨trivial, rfl⟩
  case u => exact ⟨rfl, rfl⟩
  all_goals
    simp only [declaration, Fin.cases_zero, zero, Algebra.rename, h.symbols]
    have eq := (hs ⟨1, by simp⟩ ρ g).2
    constructor
    · first | trivial | exact ⟨rfl, F.member _⟩
    · simp only [Function.comp_def, Sum.elim_inr, eq]

end Realizes

theorem realize_source : Realizes F (prior F) projection :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

namespace Split

theorem realize_target : Realizes F (model F) elimination :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem valid {H : Judgment eliminationSignature → Type}
    (holes : ∀ j, H j → (model F).Valid j)
    {j} (d : Derivation eliminationPresentation H j) : (model F).Valid j := by
  induction d with
  | hyp h => exact holes _ h
  | rule r ds ih =>
    rcases r with r | r | r | r | r
    · exact (model F).structural r ih
    · exact rules F r ih
    · exact congruences F r ih
    · exact (realize_target F).rules r ih
    · exact (realize_target F).congruences r ih

end Split
end SquareKit.NativeBit.Semantics

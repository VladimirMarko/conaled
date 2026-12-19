import Examples.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothPartialDecode

/-! Change the first argument while keeping the second open. Compare
transport in the resulting family with the chosen recovery homotopy. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothPartialCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Mixed Recenter SmoothOpenCode CodeElim PathCode
universe u

theorem actual :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt),
      N.Induces Types.own E ∧ Nonempty (N.Decoder E) ∧ Nonempty N.PartialCode := by
  obtain ⟨N, E, _, h, d⟩ := SmoothOpenDecode.actual.{u}
  exact ⟨N, E, h, d, N.partial_code⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} (C : N.PartialCode)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes))

theorem change_first (η : Env F ρ D middle) :
    C.atFirst ρ D η (left.subst firstTyped) = C.atFirst ρ _ (Sub.act F ρ D η firstTyped) left ∧
    atTerm F ρ D η A.flat (right.subst firstTyped) ≫ C.family ρ D η (left.subst firstTyped) =
      pair F ρ D η (left.subst firstTyped) (right.subst firstTyped) ≫ N.code.outerCode.code :=
  ⟨C.atFirst_subst ρ left D η firstTyped, C.apply ρ D η _ _⟩

variable (η : Env F ρ D start) {E : N.InductionAt} (B : N.Decoder E)

theorem open_change {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    (π : Y ⟶ δ L) (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k) :
    C.atFirst π _ (Env.pre F ρ D π k f e η) left = f ≫ C.atFirst ρ D η left :=
  C.atFirst_pre ρ D η left π k f e

theorem transport_recovery :
    ∃ (j : pullback Decoding.localMap (C.family ρ D η left) ⟶ N.code.outerCode.space)
      (e : N.code.outerCode.name.Restricts (decodeName (C.family ρ D η left))
        (PartialCode.arguments ρ D η left) j)
      (i : (singleton (PartialCode.pointOver ρ D η left)).total ⟶ (singleton (Flat.diag_over F.family)).total),
      C.seed ρ D η left B e ≫ j = (PathCode.reflexivity B).term ρ D η left ∧
      IsPullback i (singleton (PartialCode.pointOver ρ D η left)).display
        (Flat.pairPaths F.family) (PartialCode.arguments ρ D η left) ∧
      (B.laws.right.reindex i).atEnd false = ((C.transport ρ D η left B e).atEnd true ≫ j) ≫ B.decode ∧
      (B.laws.right.reindex i).atEnd true = i := by
  obtain ⟨j, e⟩ := C.decoded ρ D η left
  obtain ⟨i, h, _, a⟩ := C.encode ρ D η left B e
  refine ⟨j, e, i, C.seed_map ρ D η left B e, h, ?_, ?_⟩
  · rw [a]
    exact (congrArg (i ≫ ·) B.laws.right_start).trans (Category.assoc _ _ _).symm
  · exact (congrArg (i ≫ ·) B.laws.right_finish).trans (Category.comp_id _)

end Examples.SmoothPartialCode

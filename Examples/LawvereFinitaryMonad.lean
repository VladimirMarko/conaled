import SquareKit.Lawvere.FinitaryMonad
import SquareKit.Lawvere.MonadComparison
import Examples.LawvereUniversal

/-! Word operations, including the nullary word, from the actual list monad. -/
namespace SquareKit.Lawvere.FinitaryMonadExamples
open CategoryTheory

abbrev words := TypeMonad.operations (ofTypeMonad List)

theorem word_variable (n : Nat) (i : Fin n) :
    words.var i = [ULift.up i] := rfl

def emptyWord : words.Op 0 := []

theorem empty_substitution {n : Nat} (σ : Fin 0 → words.Op n) :
    words.subst emptyWord σ = [] := rfl

theorem repeated_word_substitution :
    words.subst ([ULift.up 0, ULift.up 1, ULift.up 0] : words.Op 2)
      (fun i => if i = 0 then [ULift.up 1, ULift.up 1] else ([] : words.Op 2)) =
      [ULift.up 1, ULift.up 1, ULift.up 1, ULift.up 1] := rfl

open Examples.LawvereUniversal Presentation

noncomputable def doubleNegSeven : arithmetic.Free ℤ :=
  Free.node .neg (fun _ => Free.node .neg (fun _ => Free.pure 7))

theorem doubleNegSeven_eq : doubleNegSeven = Free.pure 7 := by
  have inner : Free.node (P := arithmetic) .neg (fun _ => Free.pure (7 : ℤ)) =
      Free.mk (P := arithmetic) (.node .neg (fun _ => .leaf 7)) := Free.node_mk _ _
  exact (congrArg (fun q : arithmetic.Free ℤ =>
    Free.node (P := arithmetic) Symbol.neg (fun _ => q)) inner).trans
    ((Free.node_mk (P := arithmetic) Symbol.neg _).trans
      (Quotient.sound (FreeEqual.equation (P := arithmetic) () (fun _ => .leaf 7))))

theorem integer_monad_evaluation : integers.monadAlgebra.a doubleNegSeven = (7 : ℤ) := by
  rw [doubleNegSeven_eq]
  rfl

theorem integer_nullary_evaluation :
    integers.monadAlgebra.a (Free.node .zero (fun i => Fin.elim0 i)) = (0 : ℤ) := by
  exact EquationModel.monadAlgebra_node integers .zero Fin.elim0

theorem doubled_evaluation :
    (arithmetic.equationMonadEquivalence.functor.map doubling).f
      (integers.monadAlgebra.a doubleNegSeven) = (14 : ℤ) := by
  rw [integer_monad_evaluation]
  rfl

noncomputable def fullNativeAlgebraRecovery :
    (nativeEquationModel integers.monadAlgebra).monadAlgebra ≅ integers.monadAlgebra :=
  nativeAlgebraIso _

open CategoryTheory.Limits

example : PreservesFilteredColimitsOfSize.{0,0} arithmetic.monad.toFunctor := inferInstance

noncomputable def arithmeticRoundTrip :
    (TypeMonad.operations arithmetic.monad).freeMonad ≅ arithmetic.monad :=
  TypeMonad.recoveryIso arithmetic.monad

noncomputable def arithmeticModelComparison :
    Model (TypeMonad.operations arithmetic.monad).theory (Type 0) ≌ arithmetic.monad.Algebra :=
  TypeMonad.modelAlgebraEquivalence arithmetic.monad

/-- The categorical correspondence includes native morphisms and their recovery. -/
theorem arithmetic_identity_recovered :
    TypeMonad.homOfOperations (TypeMonad.operationsMap (𝟙 arithmetic.monad)) =
      𝟙 arithmetic.monad := TypeMonad.homOfOperations_operationsMap _

abbrev identityMonad : CategoryTheory.Monad (Type 0) := CategoryTheory.ofTypeMonad Id

instance : PreservesFilteredColimitsOfSize.{0,0} identityMonad.toFunctor :=
  inferInstanceAs (PreservesFilteredColimitsOfSize.{0,0} (𝟭 (Type 0)))

noncomputable def identityRoundTrip :
    (TypeMonad.operations identityMonad).freeMonad ≅ identityMonad :=
  TypeMonad.recoveryIso identityMonad

/-- No closed operations are introduced into a theory without constants. -/
example : IsEmpty ((TypeMonad.operations identityMonad).freeMonad.obj Empty) :=
  ⟨fun q => Empty.elim (TypeMonad.evaluate identityMonad q)⟩

/-- Recovery also applies at arity zero for a monad with a nullary operation. -/
theorem empty_word_recovered :
    TypeMonad.evaluate (ofTypeMonad List) ((words.freeMonadOperationsEquiv 0).symm emptyWord) = [] :=
  TypeMonad.evaluate_inverse _ emptyWord

end SquareKit.Lawvere.FinitaryMonadExamples

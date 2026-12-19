import Examples.SmoothUnderCode
import SquareKit.Internal.Cubical.SmoothCodeFunctionChange

/-! Replace a free function by code-refl at its fresh argument while
changing the type. Read the result at the substituted crisp argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCodeFunction
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling SmoothOpenCode SmoothUnderCode CodeFunction

abbrev diagonalCode : Unit → Boundary (extend middle .crisp A.flat) :=
  fun _ => .ofTerms (boxed fresh) (boxed fresh)
abbrev emptyCode : Empty → Boundary (extend finish .crisp A.flat.flat) := fun i => nomatch i
abbrev variableFn : CodeFunction middle A.flat Unit := .var ()
abbrev point : HasType (extend finish .crisp A.flat.flat) (.var (i := .crisp) .fresh) A.flat.flat :=
  HasType.var _

def close : Replacement diagonalCode emptyCode (secondTyped.lift .crisp A.flat) where
  value _ := .lam (.refl (boxed point))
  typed _ := .refl _

theorem identity_at_variable :
    variableFn.subst (Replacement.identity diagonalCode) = variableFn :=
  CodeFunction.unit _ _

theorem assigned_type :
    Boundary.Same ((variableFn.subst close).body.boundary emptyCode)
      ((diagonalCode ()).subst (secondTyped.lift .crisp A.flat)) :=
  CodeFunction.typed close variableFn

theorem replace_twice :
    (variableFn.subst (Replacement.identity diagonalCode)).subst close =
      variableFn.subst ((Replacement.identity diagonalCode).paste close) :=
  CodeFunction.paste _ _ _

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D finish)

abbrev noFunctions : Values emptyCode ρ D η N := fun i => nomatch i
abbrev installed := assign ρ D η secondTyped close R (noFunctions ρ D η)

theorem variable_section :
    variableFn.denote ρ _ (Sub.act F ρ D η secondTyped) R (installed R ρ D η) =
      installed R ρ D η () :=
  denote_var _ _ _ _ _ _

theorem result_type :
    (variableFn.subst close).apply (pivot.subst secondTyped) ρ D η R (noFunctions ρ D η) ≫
      N.code.outerCode.display =
      CodeTerm.argsAt ρ D η (.ofTerms (boxed diagonal) (boxed diagonal)) :=
  (variableFn.subst close).apply_over (pivot.subst secondTyped) ρ D η R (noFunctions ρ D η)

theorem applied :
    variableFn.apply pivot ρ _ (Sub.act F ρ D η secondTyped) R (installed R ρ D η) =
      R.term ρ D η (boxed diagonal) := by
  refine (apply_subst ρ pivot D η secondTyped close R (noFunctions ρ D η) variableFn).symm.trans ?_
  exact (variableFn.subst close).application (pivot.subst secondTyped) ρ D η R (noFunctions ρ D η)

end Examples.SmoothCodeFunction

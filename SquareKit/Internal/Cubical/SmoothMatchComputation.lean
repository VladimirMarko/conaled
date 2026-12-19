import SquareKit.Internal.Cubical.SmoothMatchVariables
import SquareKit.Internal.Cubical.SmoothFlatElimination

/-! Run the local rule on the interpreted motive and branch.
On a box recover the branch term in both decoder coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source
universe u v
variable {α : Type v} {V : Names.{v}} {Γ : Context α V} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (F : FlatCodes.{u+1}) (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes))
    (η : Env F ρ D Γ) (b : Ty α)

namespace CodeElim
variable {z : Raw α V .ordinary} (m : HasType Γ z b.flat)
variable {y : Raw α V .crisp} (t : HasType Γ y b)
open Binder CodeTerm Decoding SectionSpace
variable {I : Type v} {P : I → Boundary Γ} {b} {F}
    {N : PathCode F} (R : Reflexivity N) (w : Maps N X I) (o : Valid ρ D η P w)
    (T : Elim P b)

abbrev target (N : PathCode F) :=
  argsAt _ _ (environment F ρ D η b) T.motive ≫ N.code.outerCode.code

abbrev input := CodeTerm.run ρ D η R w b T.branch ≫ N.code.outerCode.front

include o in
theorem branch_over :
    input ρ D η R w T ≫ localMap = includeRaw F ρ D b ≫ target ρ D η T N := by
  have h := CodeTerm.run_over ρ D η R w b T.branch P o
  have u := congr_args _ _ (valuation F ρ D η b) T.typed
  have l := h.trans (u.trans (enter_pair F ρ D η b T.motive))
  erw [input, Category.assoc, N.code.outerCode.decoded.w, ← Category.assoc, l, Category.assoc]

abbrev Rule (F : FlatCodes.{u+1}) :=
  Universal (Flat.box F.family) (Flat.display F.family) localMap.{u}
variable (V₀ : Rule F)
abbrev Computation :=
  Run (leaf F ρ D b) (reflected F ρ D b) V₀ (target ρ D η T N) (input ρ D η R w T)

include o in
theorem calculate : Nonempty (Computation ρ D η R w T V₀) :=
  SectionSpace.run _ _ (include_fst F ρ D b) (include_snd F ρ D b) V₀ (branch_over ρ D η R w o T)

variable (J : Computation ρ D η R w T V₀)
abbrev result := atTerm F ρ D η b m ≫ J.result.value

theorem result_over :
    result ρ D η m R w T V₀ J ≫ localMap =
      argsAt ρ D η (T.motive.subst m.plug) ≫ N.code.outerCode.code := by
  erw [result, Category.assoc, Run.output, target, ← Category.assoc]
  exact congrArg (· ≫ N.code.outerCode.code) (atTerm_pair F ρ D η b m T.motive).symm

theorem result_box :
    result ρ D η (boxed t) R w T V₀ J =
      CodeTerm.eval ρ D η R w
        (T.branch.subst (Assignment.plug t (fun i => (P i).wk .crisp b))) ≫
        N.code.outerCode.front := by
  have e := Run.compute _ _ (include_fst F ρ D b) (include_snd F ρ D b) V₀ J
  erw [result, at_box, Category.assoc, e, input, ← Category.assoc, CodeTerm.run_plug]

abbrev termAt :=
  N.code.outerCode.decoded.lift (result ρ D η m R w T V₀ J)
    (argsAt ρ D η (T.motive.subst m.plug)) (result_over ρ D η m R w T V₀ J)

theorem term_front :
    termAt ρ D η m R w T V₀ J ≫ N.code.outerCode.front = result ρ D η m R w T V₀ J :=
  N.code.outerCode.decoded.lift_fst _ _ _

theorem term_over :
    termAt ρ D η m R w T V₀ J ≫ N.code.outerCode.display =
      argsAt ρ D η (T.motive.subst m.plug) :=
  N.code.outerCode.decoded.lift_snd _ _ _

include o in
theorem term_box :
    termAt ρ D η (boxed t) R w T V₀ J =
      CodeTerm.eval ρ D η R w
        (T.branch.subst (Assignment.plug t (fun i => (P i).wk .crisp b))) := by
  apply N.code.outerCode.decoded.hom_ext
  · exact (term_front _ _ _ _ _ _ _ _ _).trans (result_box _ _ _ _ _ _ _ _ _)
  · refine (term_over _ _ _ _ _ _ _ _ _).trans ?_
    have h := CodeTerm.run_over ρ D η R w b T.branch P o
    have u := congr_args _ _ (valuation F ρ D η b) T.typed
    have a := h.trans (u.trans (enter_pair F ρ D η b T.motive))
    refine (atTerm_pair F ρ D η b (boxed t) T.motive).trans ?_
    rw [at_box]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (argument F ρ D b (t.eval F ρ D η) ≫ ·) a.symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ N.code.outerCode.display) (CodeTerm.run_plug ρ D η R w b t T.branch P).symm)

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

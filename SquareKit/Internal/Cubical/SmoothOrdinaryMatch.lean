import SquareKit.Internal.Cubical.SmoothOrdinaryBranch

/-! Supply a computed Code branch to the ordinary Flat eliminator.
Its one contextual variable is interpreted by the branch expression. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source CodeElim
universe u v

structure Match {α : Type v} {V : Names.{v}} {Γ : Context α V} {I : Kind → Type v}
    (b : Ty α) (U : Declarations (extend Γ .crisp b) I) where
  motive : Boundary (extend Γ .ordinary b.flat)
  branch : Term (extend Γ .crisp b) I .code
  typed : Boundary.Same (branch.boundary U) (motive.subst (enterTyped Γ b))

namespace Match
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (ρ : X ⟶ δ K) (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ) (h : σ.Typed Γ Δ) {b : Ty α}
    {I J : Kind → Type v} {s : Kind} {U : Declarations (extend Γ .crisp b) I}
    {Z : Declarations (extend Δ .crisp (b.subst σ.types)) J}
    {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E} (R : PathCode.OrdinaryRecovery D)
    (r : Assignment U Z (h.lift .crisp b))
    (w : Maps N (pullback ρ (delta (Binder.project F A b))) I)
    (y : Maps N (pullback ρ (delta (Binder.project F B (b.subst σ.types)))) J)
    {x : Raw α V .crisp} (t : HasType Γ x b)


variable (T : Match b U) (V₀ : Rule F)

def replace : Match (b.subst σ.types) Z where
  motive := T.motive.subst (h.lift .ordinary b.flat)
  branch := T.branch.subst r
  typed := by
    erw [← branch_type h T.motive]
    exact (Term.typed r T.branch).trans (T.typed.subst (h.lift .crisp b))

abbrev slot : PUnit.{v+1} → Boundary (extend Γ .crisp b) := fun _ => T.branch.boundary U

def body : Body b T.slot where
  motive := T.motive
  branch := .var .unit
  typed := T.typed

def change : CodeTerm.Assignment T.slot (T.replace h r).slot (h.lift .crisp b) where
  value := .var
  typed _ := Term.typed r T.branch

abbrev input : CodeTerm.Maps N (pullback ρ (delta (Binder.project F A b))) PUnit.{v+1} :=
  fun _ => eval R _ _ (Binder.valuation F ρ A η b) w T.branch

theorem valid (o : Valid _ _ (Binder.valuation F ρ A η b) U w) :
    CodeTerm.Valid _ _ (Binder.valuation F ρ A η b) T.slot (T.input ρ A η R w) :=
  fun _ => eval_over R _ _ _ w o T.branch

abbrev Computation :=
  Body.Computation ρ A η (PathCode.reflexivity D) (T.input ρ A η R w) T.body V₀

theorem calculate (o : Valid _ _ (Binder.valuation F ρ A η b) U w) :
    Nonempty (T.Computation ρ A η R w V₀) :=
  Body.calculate ρ A η _ _ (T.valid ρ A η R w o) T.body V₀

variable {z : Raw α V .ordinary} (m : HasType Γ z b.flat)

abbrev termAt (H : T.Computation ρ A η R w V₀) :=
  Body.termAt ρ A η m (PathCode.reflexivity D) (T.input ρ A η R w) T.body V₀ H

theorem compute (o : Valid _ _ (Binder.valuation F ρ A η b) U w)
    (H : T.Computation ρ A η R w V₀) :
    T.termAt ρ A η R w V₀ (boxed t) H =
      eval R ρ A η (Branch.atArgument ρ A η b w t) (T.branch.subst (Assignment.plug t U)) :=
  (Body.term_box ρ A η t _ _ (T.valid ρ A η R w o) T.body V₀ H).trans
    (Branch.eval_plug ρ A η b R w t U T.branch).symm

theorem term_subst
    (L : T.Computation ρ _ (Sub.act F ρ B ζ h) R (Branch.act ρ B ζ h b R r y) V₀)
    (H : (T.replace h r).Computation ρ B ζ R y V₀) :
    (T.replace h r).termAt ρ B ζ R y V₀ (m.subst h) H =
      T.termAt ρ _ (Sub.act F ρ B ζ h) R (Branch.act ρ B ζ h b R r y) V₀ m L :=
  (Body.compare _ (Body.same_base ρ) h ζ (Body.same_type B σ) (Body.same_variable ρ B ζ h)
    (PathCode.reflexivity D) m T.body (T.change h r)
    (T.input ρ _ (Sub.act F ρ B ζ h) R (Branch.act ρ B ζ h b R r y))
    ((T.replace h r).input ρ B ζ R y) V₀ L H
    (Branch.act_eval ρ B ζ h b R r y T.branch)).trans (Category.id_comp _)

end Match
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

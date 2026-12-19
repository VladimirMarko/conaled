import SquareKit.Internal.Cubical.SmoothMixedTerm
import SquareKit.Internal.Cubical.SmoothOrdinarySubstitution
import SquareKit.Internal.Cubical.SmoothPathSubstitution

/-! Combine ordinary maps and crisp path arguments in the same valuation.
A mixed substitution acts on that valuation componentwise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat PathCode
universe u v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Kind → Type v} {s : Kind}
    {U U' U'' : Type v} {P : U → PathBoundary Γ} {Q : U' → PathBoundary Δ}
    {S : U'' → PathBoundary Θ} {M : Declarations Γ I} {O : Declarations Δ J}
    {T : Declarations Θ L} {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (R : OrdinaryRecovery D) {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (w : Maps N X I) (z : PathTerm.Maps N K U)

def values : Maps N X (WithPaths I U)
  | .code => Sum.elim (w .code) (PathTerm.boxMaps ρ z)
  | .path => w .path

theorem valid_values (a : Valid ρ A η M w) (b : PathTerm.Valid ρ A η P z) :
    Valid ρ A η (declarations M P) (values ρ w z) := by
  intro s i
  cases s with
  | path => exact a .path i
  | code =>
    cases i with
    | inl i => exact a .code i
    | inr i => exact b.box ρ A η z i

theorem eval_boxPath (t : PathTerm Γ U) :
    eval R ρ A η (values ρ w z) (boxPath I t) =
      ρ ≫ delta (PathTerm.eval ρ A η z t) ≫ PathTerm.leaf N := by
  refine Eq.trans ?_ (PathTerm.eval_box ρ A η z D t)
  cases t <;> rfl

theorem decode_boxPath (t : PathTerm Γ U) :
    eval R ρ A η (values ρ w z) (boxPath I t).decode =
      ρ ≫ delta (PathTerm.eval ρ A η z t) ≫ D.branch.value ≫ D.along := by
  refine Eq.trans ?_ (PathTerm.decode_box ρ A η z D t)
  cases t <;> rfl

theorem recover_boxPath (t : PathTerm Γ U) :
    recovery R ρ A η (values ρ w z) (boxPath I t) =
      (D.recovery.crisp.line.reindex (ρ ≫ delta (PathTerm.eval ρ A η z t))).post
        N.code.outerCode.unit := by
  refine Eq.trans ?_ (PathTerm.recover_box ρ A η z D t)
  rw [recovery, R.left]
  cases t <;> rfl

theorem values_pre {K' : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ K')
    (l : K' ⟶ K) (j : Y ⟶ X) (e : j ≫ ρ = π ≫ delta l) :
    values π (restrict j w) (PathTerm.restrict l z) = restrict j (values ρ w z) := by
  funext s i
  cases s with
  | path => rfl
  | code =>
    cases i with
    | inl => rfl
    | inr i => exact congrFun (PathTerm.box_pre ρ z π l j e) i

namespace MixedAssignment
variable (f : MixedAssignment M P O Q h)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ) (v : Maps N X J) (y : PathTerm.Maps N K U')

def act : Maps N X I
  | .code, i => f.ordinary.act R ρ B ζ (values ρ v y) .code (.inl i)
  | .path, i => f.ordinary.act R ρ B ζ (values ρ v y) .path i

theorem act_values :
    f.ordinary.act R ρ B ζ (values ρ v y) =
      values ρ (f.act R ρ B ζ v y) (f.crisp.act ρ B ζ y) := by
  funext s i
  cases s with
  | path => rfl
  | code =>
    cases i with
    | inl => rfl
    | inr i =>
      rw [Assignment.act, f.on_box]
      exact eval_boxPath R ρ B ζ v y _

theorem valid (a : Valid ρ B ζ O v) (b : PathTerm.Valid ρ B ζ Q y) :
    Valid ρ _ (Sub.act F ρ B ζ h) M (f.act R ρ B ζ v y) ∧
    PathTerm.Valid ρ _ (Sub.act F ρ B ζ h) P (f.crisp.act ρ B ζ y) := by
  have c := f.ordinary.valid R ρ B ζ _ (valid_values ρ B ζ v y a b)
  refine ⟨?_, f.crisp.valid ρ B ζ y b⟩
  intro s i
  cases s with
  | code => exact c .code (.inl i)
  | path => exact c .path i

theorem subst (t : Term Γ (WithPaths I U) s) :
    let a := Sub.act F ρ B ζ h
    let b := values ρ (f.act R ρ B ζ v y) (f.crisp.act ρ B ζ y)
    eval R ρ B ζ (values ρ v y) (t.subst f.ordinary) = eval R ρ _ a b t ∧
    recovery R ρ B ζ (values ρ v y) (t.subst f.ordinary) = recovery R ρ _ a b t := by
  dsimp only
  rw [← f.act_values R ρ B ζ v y]
  exact ⟨eval_subst f.ordinary R ρ B ζ _ t, recovery_subst f.ordinary R ρ B ζ _ t⟩

variable (k : MixedAssignment O Q T S g)
    (C : γ → (K ⟶ F.codes)) (ξ : Env F ρ C Θ) (u : Maps N X L) (x : PathTerm.Maps N K U'')

theorem act_paste :
    f.act R ρ _ (Sub.act F ρ C ξ g) (k.act R ρ C ξ u x) (k.crisp.act ρ C ξ x) =
      (f.paste k).act R ρ C ξ u x := by
  funext s i
  cases s with
  | code => exact (k.subst R ρ C ξ u x (f.ordinary.value .code (.inl i))).1.symm
  | path => exact (k.subst R ρ C ξ u x (f.ordinary.value .path i)).1.symm

end MixedAssignment
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

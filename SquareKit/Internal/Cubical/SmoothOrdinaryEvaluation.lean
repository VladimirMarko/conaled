import SquareKit.Internal.Cubical.SmoothOrdinaryTerm
import SquareKit.Internal.Cubical.SmoothOrdinaryRecovery

/-! Interpret nested encoders and decoders at one ordinary induction.
The validity judgment uses the same endpoint map in both sorts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat PathCode
universe u v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Kind → Type v} {s : Kind}
variable {P : Declarations Γ I} {Q : Declarations Δ J} {S : Declarations Θ L}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (R : OrdinaryRecovery D) {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ)

abbrev total (N : PathCode F) : Kind → Ordinary.{u+1}
  | .code => N.code.outerCode.space
  | .path => (basedPaths F).total

def display (N : PathCode F) : (s : Kind) → (total N s ⟶ args F)
  | .code => N.code.outerCode.display
  | .path => pairPaths F.family

abbrev Maps (N : PathCode F) (X : Ordinary.{u+1}) (I : Kind → Type v) :=
  ∀ s, I s → (X ⟶ total N s)

variable (w : Maps N X I) (v : Maps N X J)

def Valid (P : Declarations Γ I) (w : Maps N X I) :=
  ∀ s i, w s i ≫ display N s = CodeTerm.argsAt ρ A η (P s i)

def diagonal : (s : Kind) → (Flat.space F.family ⟶ total N s)
  | .code => D.sectionMap
  | .path => R.point

theorem diagonal_over (s : Kind) : diagonal R s ≫ display N s = Flat.diag F.family := by
  cases s
  · exact D.over
  · exact R.over

def eval {s : Kind} : Term Γ I s → (X ⟶ total N s)
  | .var i => w _ i
  | .refl s t => endpoint F ρ A η t ≫ diagonal R s
  | .encode t => eval t ≫ D.laws.inv
  | .decode t => eval t ≫ D.decode

theorem eval_over (o : Valid ρ A η P w) (t : Term Γ I s) :
    eval R ρ A η w t ≫ display N s = CodeTerm.argsAt ρ A η (t.boundary P) := by
  induction t with
  | var i => exact o _ i
  | refl s t =>
    refine (Category.assoc _ _ _).trans ((congrArg (endpoint F ρ A η t ≫ ·)
      (diagonal_over R s)).trans ?_)
    exact ((congrArg (endpoint F ρ A η t ≫ ·) D.over.symm).trans
      (Category.assoc _ _ _).symm).trans ((PathCode.reflexivity D).term_over ρ A η t)
  | encode t ih =>
    exact (Category.assoc _ _ _).trans ((congrArg (eval R ρ A η w t ≫ ·) D.laws.inv_over).trans ih)
  | decode t ih =>
    exact (Category.assoc _ _ _).trans ((congrArg (eval R ρ A η w t ≫ ·) D.laws.over).trans ih)

theorem eval_embed (t : CodeTerm Γ (I .code)) :
    eval R ρ A η w (embed t) = CodeTerm.eval ρ A η (PathCode.reflexivity D) (w .code) t := by
  cases t <;> rfl

def Assignment.act : Maps N X I := fun s i => eval R ρ B ζ v (f.value s i)

theorem Assignment.valid (o : Valid ρ B ζ Q v) :
    Valid ρ _ (Sub.act F ρ B ζ h) P (f.act R ρ B ζ v) := by
  intro s i
  refine (eval_over R ρ B ζ v o (f.value s i)).trans ?_
  refine (CodeTerm.congr_args ρ B ζ (f.typed s i)).trans ?_
  exact pair_subst F ρ B ζ h (P s i).left (P s i).right

theorem eval_subst (t : Term Γ I s) :
    eval R ρ B ζ v (t.subst f) =
      eval R ρ _ (Sub.act F ρ B ζ h) (f.act R ρ B ζ v) t := by
  induction t with
  | var => rfl
  | refl s t => exact congrArg (· ≫ diagonal R s) (endpoint_subst F ρ B ζ h t)
  | encode _ ih => exact congrArg (· ≫ D.laws.inv) ih
  | decode _ ih => exact congrArg (· ≫ D.decode) ih

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

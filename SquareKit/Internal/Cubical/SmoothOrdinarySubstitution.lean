import SquareKit.Internal.Cubical.SmoothOrdinaryEvaluation

/-! Both recoveries at arbitrary open expressions, with the chosen
lines preserved through simultaneous substitution and base change. -/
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
variable (w : Maps N X I) (v : Maps N X J)
    {K' : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ K')
    (l : K' ⟶ K) (j : Y ⟶ X) (e : j ≫ ρ = π ≫ delta l)

abbrev restrict (w : Maps N X I) : Maps N Y I := fun s i => j ≫ w s i

theorem Valid.pre (o : Valid ρ A η P w) :
    Valid π _ (Env.pre F ρ A π l j e η) P (restrict j w) := by
  intro s i
  refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (o s i)).trans ?_)
  exact (pair_pre F ρ A π l j e η (P s i).left (P s i).right).symm

theorem eval_pre (t : Term Γ I s) :
    eval R π _ (Env.pre F ρ A π l j e η) (restrict j w) t = j ≫ eval R ρ A η w t := by
  induction t with
  | var => rfl
  | refl s t =>
    exact (congrArg (· ≫ diagonal R s) (endpoint_pre F ρ A π l j e η t)).trans (Category.assoc _ _ _)
  | encode _ ih => exact (congrArg (· ≫ D.laws.inv) ih).trans (Category.assoc _ _ _)
  | decode _ ih => exact (congrArg (· ≫ D.decode) ih).trans (Category.assoc _ _ _)

def Term.roundTrip : {s : Kind} → Term Γ I s → Term Γ I s
  | .code, t => t.decode.encode
  | .path, t => t.encode.decode

def recovery : {s : Kind} → Term Γ I s → Line X (total N s)
  | .code, t => R.laws.left.reindex (eval R ρ A η w t)
  | .path, t => R.laws.right.reindex (eval R ρ A η w t)

theorem recovery_ends (o : Valid ρ A η P w) (t : Term Γ I s) :
    let H := recovery R ρ A η w t
    H.Above (display N s) (Line.const (CodeTerm.argsAt ρ A η (t.boundary P))) ∧
    H.atEnd false = eval R ρ A η w t.roundTrip ∧ H.atEnd true = eval R ρ A η w t := by
  intro H
  rw [← eval_over R ρ A η w o t]
  cases s with
  | code =>
    refine ⟨fun x i => R.laws.left_over (atLabel (eval R ρ A η w t) x) i, ?_, ?_⟩
    · exact (congrArg (eval R ρ A η w t ≫ ·) (R.laws.left_start.trans
        (congrArg (D.decode ≫ ·) R.encoder))).trans (Category.assoc _ _ _).symm
    · exact (congrArg (eval R ρ A η w t ≫ ·) R.laws.left_finish).trans (Category.comp_id _)
  | path =>
    refine ⟨fun x i => R.laws.right_over (atLabel (eval R ρ A η w t) x) i, ?_, ?_⟩
    · exact (congrArg (eval R ρ A η w t ≫ ·) (R.laws.right_start.trans
        (congrArg (· ≫ D.decode) R.encoder))).trans (Category.assoc _ _ _).symm
    · exact (congrArg (eval R ρ A η w t ≫ ·) R.laws.right_finish).trans (Category.comp_id _)

theorem recovery_pre (t : Term Γ I s) :
    recovery R π _ (Env.pre F ρ A π l j e η) (restrict j w) t = (recovery R ρ A η w t).reindex j := by
  cases s
  · exact congrArg R.laws.left.reindex (eval_pre R ρ A η w π l j e t)
  · exact congrArg R.laws.right.reindex (eval_pre R ρ A η w π l j e t)

theorem recovery_subst (t : Term Γ I s) :
    recovery R ρ B ζ v (t.subst f) =
      recovery R ρ _ (Sub.act F ρ B ζ h) (f.act R ρ B ζ v) t := by
  cases s
  · exact congrArg R.laws.left.reindex (eval_subst f R ρ B ζ v t)
  · exact congrArg R.laws.right.reindex (eval_subst f R ρ B ζ v t)

variable (H : γ → (K ⟶ F.codes)) (ξ : Env F ρ H Θ) (z : Maps N X L)

theorem Assignment.act_paste :
    f.act R ρ _ (Sub.act F ρ H ξ g) (k.act R ρ H ξ z) = (f.paste k).act R ρ H ξ z := by
  funext s i
  exact (eval_subst k R ρ H ξ z (f.value s i)).symm

theorem recovery_paste (t : Term Γ I s) :
    recovery R ρ H ξ z ((t.subst f).subst k) = recovery R ρ H ξ z (t.subst (f.paste k)) :=
  congrArg (recovery R ρ H ξ z) (Term.paste f k t)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

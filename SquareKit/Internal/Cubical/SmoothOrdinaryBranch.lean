import SquareKit.Internal.Cubical.SmoothOrdinaryScope
import SquareKit.Internal.Cubical.SmoothOrdinarySubstitution
import SquareKit.Internal.Cubical.SmoothMatchAssignment

/-! Evaluate both ordinary sorts over a fresh crisp variable. Compare
the branch contexts by the two projections of the raw pullback. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source CodeElim
open CodeTerm (given endpoint_plug)
open CodeElim.Body (forward backward same_base same_type same_variable forward_backward backward_forward)
universe u v
namespace Branch
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (ρ : X ⟶ δ K) (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ) (h : σ.Typed Γ Δ) (b : Ty α)
    {I J : Kind → Type v} {s : Kind} {U : Declarations (extend Γ .crisp b) I}
    {Z : Declarations (extend Δ .crisp (b.subst σ.types)) J}
    {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E} (R : PathCode.OrdinaryRecovery D)
    (r : Assignment U Z (h.lift .crisp b))
    (w : Maps N (pullback ρ (delta (Binder.project F A b))) I)
    (y : Maps N (pullback ρ (delta (Binder.project F B (b.subst σ.types)))) J)
    {x : Raw α V .crisp} (t : HasType Γ x b)

abbrev atArgument := restrict (given ρ A η b t) w

theorem eval_plug (U : Declarations (extend Γ .crisp b) I) (m : Term (extend Γ .crisp b) I s) :
    eval R ρ A η (atArgument ρ A η b w t) (m.subst (Assignment.plug t U)) =
      given ρ A η b t ≫ eval R _ _ (Binder.valuation F ρ A η b) w m := by
  induction m with
  | var => rfl
  | refl k l =>
    exact (congrArg (· ≫ diagonal R k) (endpoint_plug ρ A η b t l)).trans (Category.assoc _ _ _)
  | encode _ ih => exact (congrArg (· ≫ D.laws.inv) ih).trans (Category.assoc _ _ _)
  | decode _ ih => exact (congrArg (· ≫ D.decode) ih).trans (Category.assoc _ _ _)

theorem valid_at (o : Valid _ _ (Binder.valuation F ρ A η b) U w) :
    Valid ρ A η (atPoint t U) (atArgument ρ A η b w t) := by
  intro k i
  refine (Category.assoc _ _ _).trans ((congrArg (given ρ A η b t ≫ ·) (o k i)).trans ?_)
  apply pullback.hom_ext
  · erw [CodeTerm.argsAt, pair, Category.assoc, pullback.lift_fst, CodeTerm.argsAt, pair, pullback.lift_fst]
    exact (endpoint_plug ρ A η b t (U k i).left).symm
  · erw [CodeTerm.argsAt, pair, Category.assoc, pullback.lift_snd, CodeTerm.argsAt, pair, pullback.lift_snd]
    exact (endpoint_plug ρ A η b t (U k i).right).symm

abbrev act :=
  restrict (backward σ ρ B b)
    (r.act R _ _ (Binder.valuation F ρ B ζ (b.subst σ.types)) y)

theorem act_eval (m : Term (extend Γ .crisp b) I s) :
    eval R _ _ (Binder.valuation F ρ B ζ (b.subst σ.types)) y (m.subst r) =
      forward σ ρ B b ≫ eval R _ _ (Binder.valuation F ρ _ (Sub.act F ρ B ζ h) b)
        (act ρ B ζ h b R r y) m := by
  induction m with
  | var i =>
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (forward_backward σ ρ B b)).trans (Category.id_comp _))).symm
  | refl k m =>
    refine (congrArg (· ≫ diagonal R k) (restrict_endpoint F _ _
      (Binder.valuation F ρ _ (Sub.act F ρ B ζ h) b)
      _ _ _ (raw_base b (same_base ρ) (same_type B σ)) (h.lift .crisp b) _ _
      (raw_type b (same_type B σ)) (raw_variable _ b (same_base ρ) h ζ
        (same_type B σ) (same_variable ρ B ζ h)) m)).trans ?_
    exact Category.assoc _ _ _
  | encode _ ih => exact (congrArg (· ≫ D.laws.inv) ih).trans (Category.assoc _ _ _)
  | decode _ ih => exact (congrArg (· ≫ D.decode) ih).trans (Category.assoc _ _ _)

theorem act_valid (o : Valid _ _ (Binder.valuation F ρ B ζ (b.subst σ.types)) Z y) :
    Valid _ _ (Binder.valuation F ρ _ (Sub.act F ρ B ζ h) b) U (act ρ B ζ h b R r y) := by
  intro k i
  have a := (eval_over R _ _ _ y o (r.value k i)).trans (CodeTerm.congr_args _ _ _ (r.typed k i))
  have p := restrict_pair F _ _ (Binder.valuation F ρ _ (Sub.act F ρ B ζ h) b) _ _ _
    (raw_base b (same_base ρ) (same_type B σ)) (h.lift .crisp b) _ _
    (raw_type b (same_type B σ)) (raw_variable _ b (same_base ρ) h ζ
      (same_type B σ) (same_variable ρ B ζ h)) (U k i)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (backward σ ρ B b ≫ ·) (a.trans p)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (backward_forward σ ρ B b)).trans (Category.id_comp _)

theorem act_recovery (m : Term (extend Γ .crisp b) I s) :
    recovery R _ _ (Binder.valuation F ρ B ζ (b.subst σ.types)) y (m.subst r) =
      (recovery R _ _ (Binder.valuation F ρ _ (Sub.act F ρ B ζ h) b)
        (act ρ B ζ h b R r y) m).reindex (forward σ ρ B b) := by
  cases s
  · exact congrArg R.laws.left.reindex (act_eval ρ B ζ h b R r y m)
  · exact congrArg R.laws.right.reindex (act_eval ρ B ζ h b R r y m)

end Branch
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

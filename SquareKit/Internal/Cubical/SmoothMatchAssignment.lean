import SquareKit.Internal.Cubical.SmoothMatchBody

/-! Interpret dependent assignments before and after an ordinary match. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source
universe u v
namespace CodeElim.Body
open CodeTerm
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (ρ : X ⟶ δ K) (E : β → (K ⟶ F.codes))
    (ζ : Env F ρ E Δ) (h : σ.Typed Γ Δ) (b : Ty α)

variable {I M : Type v} {U : I → Boundary (extend Γ .crisp b)}
    {Z : M → Boundary (extend Δ .crisp (b.subst σ.types))}
    {N : PathCode F} (R : Reflexivity N)
    (r : Assignment U Z (h.lift .crisp b))
    (y : Maps N (pullback ρ (delta (Binder.project F E (b.subst σ.types)))) M)

abbrev act :=
  CodeTerm.restrict (backward σ ρ E b)
    (r.act _ _ (Binder.valuation F ρ E ζ (b.subst σ.types)) R y)

theorem act_eval (t : CodeTerm (extend Γ .crisp b) I) :
    eval _ _ (Binder.valuation F ρ E ζ (b.subst σ.types)) R y (t.subst r) =
      forward σ ρ E b ≫ eval _ _ (Binder.valuation F ρ _ (Sub.act F ρ E ζ h) b) R
        (act ρ E ζ h b R r y) t := by
  cases t with
  | var i =>
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (forward_backward σ ρ E b)).trans (Category.id_comp _))).symm
  | refl m =>
    refine (congrArg (· ≫ R.sectionMap) (restrict_endpoint F _ _
      (Binder.valuation F ρ _ (Sub.act F ρ E ζ h) b)
      _ _ _ (raw_base b (same_base ρ) (same_type E σ)) (h.lift .crisp b) _ _
      (raw_type b (same_type E σ)) (raw_variable _ b (same_base ρ) h ζ
        (same_type E σ) (same_variable ρ E ζ h)) m)).trans ?_
    exact Category.assoc _ _ _

theorem act_valid (o : Valid _ _ (Binder.valuation F ρ E ζ (b.subst σ.types)) Z y) :
    Valid _ _ (Binder.valuation F ρ _ (Sub.act F ρ E ζ h) b) U (act ρ E ζ h b R r y) := by
  intro i
  have a := (eval_over _ _ _ R y o (r.value i)).trans (congr_args _ _ _ (r.typed i))
  have p := restrict_pair F _ _ (Binder.valuation F ρ _ (Sub.act F ρ E ζ h) b) _ _ _
    (raw_base b (same_base ρ) (same_type E σ)) (h.lift .crisp b) _ _
    (raw_type b (same_type E σ)) (raw_variable _ b (same_base ρ) h ζ
      (same_type E σ) (same_variable ρ E ζ h)) (U i)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (backward σ ρ E b ≫ ·) (a.trans p)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (backward_forward σ ρ E b)).trans (Category.id_comp _)

variable (B : Body b U) {z : Raw α V .ordinary} (m : HasType Γ z b.flat)
    (V₀ : Rule F)

theorem term_subst
    (J : Computation ρ _ (Sub.act F ρ E ζ h) R (act ρ E ζ h b R r y) B V₀)
    (H : Computation ρ E ζ R y (B.replace h r) V₀) :
    termAt ρ E ζ (m.subst h) R y (B.replace h r) V₀ H =
      termAt ρ _ (Sub.act F ρ E ζ h) m R (act ρ E ζ h b R r y) B V₀ J :=
  (compare _ (same_base ρ) h ζ (same_type E σ) (same_variable ρ E ζ h) R m B r _ y V₀ J H
    (act_eval ρ E ζ h b R r y B.branch)).trans (Category.id_comp _)

end CodeElim.Body
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

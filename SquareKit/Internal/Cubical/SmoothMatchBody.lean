import SquareKit.Internal.Cubical.SmoothMatchNatural

/-! Substitution changes the presentation of the raw branch context.
Recover its inverse by the two projections of the raw pullback. -/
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

theorem same_base : 𝟙 X ≫ ρ = ρ ≫ delta (𝟙 K) :=
  (Category.id_comp _).trans (Category.comp_id _).symm

abbrev assigned (σ : Sub α β V W) (x : α) := (σ.types x).eval F E
theorem same_type (σ : Sub α β V W) (x : α) :
    (σ.types x).eval F E = 𝟙 K ≫ assigned E σ x := (Category.id_comp _).symm

theorem same_variable (i : Zone) (y : V i) :
    ((h i y).eval F ρ E ζ).val =
      change ρ ρ (𝟙 K) (𝟙 X) i ≫ (Sub.act F ρ E ζ h i y).val := by
  cases i <;> exact (Category.id_comp _).symm

private theorem inverse {A B C D T : Ordinary.{u+1}}
    {p : A ⟶ C} {q : A ⟶ D} {r : B ⟶ C} {s : B ⟶ D} {a : C ⟶ T} {d : D ⟶ T}
    (H : IsPullback p q a d) (f : A ⟶ B) (g : B ⟶ A)
    (l : f ≫ r = p) (m : f ≫ s = q) (i : g ≫ p = r) (j : g ≫ q = s) :
    f ≫ g = 𝟙 _ := by
  apply H.hom_ext
  · rw [Category.assoc, i, l, Category.id_comp]
  · rw [Category.assoc, j, m, Category.id_comp]

section
variable (σ)
abbrev forward := onRaw b (same_base ρ) (same_type E σ)
abbrev backward :=
  (leaf F ρ E (b.subst σ.types)).lift (forget F ρ (assigned E σ) b)
    (parameter F ρ (assigned E σ) b) (by
      have z := code_change b (same_base ρ) (same_type E σ)
      rw [Category.id_comp] at z
      exact (congrArg (forget F ρ (assigned E σ) b ≫ ·) z.symm).trans
        (leaf F ρ (assigned E σ) b).w)

theorem forward_backward :
    forward σ ρ E b ≫ backward σ ρ E b = 𝟙 _ := by
  exact inverse (leaf F ρ E (b.subst σ.types)) _ _
    ((raw_drop b (same_base ρ) (same_type E σ)).trans (Category.comp_id _))
    (raw_label b (same_base ρ) (same_type E σ))
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)

theorem backward_forward :
    backward σ ρ E b ≫ forward σ ρ E b = 𝟙 _ := by
  exact inverse (leaf F ρ (assigned E σ) b) _ _
    (r := forget F ρ E (b.subst σ.types)) (s := parameter F ρ E (b.subst σ.types))
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
    ((raw_drop b (same_base ρ) (same_type E σ)).trans (Category.comp_id _))
    (raw_label b (same_base ρ) (same_type E σ))

end

variable {I : Type v} (U : I → Boundary (extend Γ .crisp b))
    {N : PathCode F} (R : Reflexivity N)
    {D : α → (K ⟶ F.codes)} (η : Env F ρ D Γ)
    (w : Maps N (pullback ρ (delta (Binder.project F D b))) I)
    {z : Raw α V .crisp} (t : HasType Γ z b)

abbrev atArgument := CodeTerm.restrict (given ρ D η b t) w

theorem valid_at (o : Valid _ _ (Binder.valuation F ρ D η b) U w) :
    Valid ρ D η (fun i => (U i).subst t.plug) (atArgument ρ b η w t) := by
  intro i
  refine (Category.assoc _ _ _).trans ((congrArg (given ρ D η b t ≫ ·) (o i)).trans ?_)
  apply pullback.hom_ext
  · erw [argsAt, pair, Category.assoc, pullback.lift_fst, argsAt, pair, pullback.lift_fst]
    exact (endpoint_plug ρ D η b t (U i).left).symm
  · erw [argsAt, pair, Category.assoc, pullback.lift_snd, argsAt, pair, pullback.lift_snd]
    exact (endpoint_plug ρ D η b t (U i).right).symm

theorem eval_plug (m : CodeTerm (extend Γ .crisp b) I) :
    eval ρ D η R (atArgument ρ b η w t) (m.subst (Assignment.plug t U)) =
      given ρ D η b t ≫ eval _ _ (Binder.valuation F ρ D η b) R w m := by
  cases m with
  | var => rfl
  | refl l =>
    exact (congrArg (· ≫ R.sectionMap) (endpoint_plug ρ D η b t l)).trans (Category.assoc _ _ _)

variable {U}
theorem compute (o : Valid _ _ (Binder.valuation F ρ D η b) U w)
    (B : Body b U) (V₀ : Rule F) (J : Computation ρ D η R w B V₀) :
    termAt ρ D η (boxed t) R w B V₀ J =
      eval ρ D η R (atArgument ρ b η w t) (B.branch.subst (Assignment.plug t U)) :=
  (term_box ρ D η t R w o B V₀ J).trans (eval_plug ρ b U R η w t B.branch).symm

end CodeElim.Body
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

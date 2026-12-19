import SquareKit.Internal.Cubical.SmoothCodeFunction

/-! Interpret simultaneous assignments by abstracting the assigned
bodies. Compare the uncurried maps before applying to a crisp term. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.CodeFunction
open CategoryTheory Limits IndexedTree Points StageFilling Mixed CodeTerm SectionSpace CodeElim CodeElim.Body
universe u v
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {b : Ty α} {I J : Type v}
    {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    {N : PathCode F} {P : I → Boundary (extend Γ .crisp b)}
    (v : Maps N (pullback ρ (delta (Binder.project F D b))) I)
    (o : Valid _ _ (Binder.valuation F ρ D η b) P v)

def abstractValues : Values P ρ D η N :=
  fun i => currySection _ _ ⟨pullback.lift (v i) (𝟙 _) ((o i).trans (Category.id_comp _).symm),
    pullback.lift_snd _ _ _⟩

theorem read_abstractValues : read ρ D η (abstractValues ρ D η v o) = v := by
  funext i
  unfold read abstractValues
  change ((currySection _ _).symm (currySection _ _ _)).val ≫ _ = _
  rw [Equiv.symm_apply_apply]
  exact pullback.lift_fst _ _ _

variable {x : Raw α V .crisp} (t : HasType Γ x b)

theorem given_parameter :
    given ρ D η b t ≫ CodeElim.parameter F ρ D b = ρ ≫ delta ((t.eval F ρ D η).val.app here) := by
  erw [CodeElim.parameter, ← Category.assoc, Binder.argument_base, Category.assoc]
  have k : Binder.choosePoint F ρ D b (t.eval F ρ D η) ≫ Binder.first F D b =
      (t.eval F ρ D η).val.app here := pullback.lift_fst _ _ _
  exact congrArg (fun z => ρ ≫ delta z) k

variable (E : β → (K ⟶ F.codes)) (ζ : Env F ρ E Δ) (h : σ.Typed Γ Δ)
    {Q : J → Boundary (extend Δ .crisp (b.subst σ.types))}
    (r : Replacement P Q (h.lift .crisp b)) (R : Reflexivity N)
    (w : Values Q ρ E ζ N) (f : CodeFunction Γ b I)

theorem given_forward :
    given ρ E ζ _ (t.subst h) ≫ forward σ ρ E b = given ρ _ (Sub.act F ρ E ζ h) b t := by
  apply (leaf F ρ (assigned E σ) b).hom_ext
  · have a := (raw_drop b (same_base ρ) (same_type E σ)).trans (Category.comp_id _)
    erw [Category.assoc, a, Binder.argument_over, Binder.argument_over]
  · erw [Category.assoc, raw_label b (same_base ρ) (same_type E σ),
      given_parameter, given_parameter, HasType.eval_subst]

def assign : Values P ρ (assigned E σ) (Sub.act F ρ E ζ h) N :=
  abstractValues _ _ _ _ (act_valid ρ E ζ h b R r.under _ (valid ρ E ζ w))

theorem run_subst :
    (f.subst r).run ρ E ζ R w =
      forward σ ρ E b ≫ f.run ρ _ (Sub.act F ρ E ζ h) R (assign ρ E ζ h r R w) := by
  unfold run assign
  rw [body_subst, read_abstractValues]
  exact act_eval ρ E ζ h b R r.under _ f.body

theorem apply_subst :
    (f.subst r).apply (t.subst h) ρ E ζ R w =
      f.apply t ρ _ (Sub.act F ρ E ζ h) R (assign ρ E ζ h r R w) := by
  rw [beta, beta, run_subst, ← Category.assoc, given_forward]

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.CodeFunction

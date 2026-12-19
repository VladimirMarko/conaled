import SquareKit.Internal.Cubical.SmoothPathBox

/-! Restrict the crisp argument and its box together. A simultaneous
assignment acts on the same ordinary map as its boxed assignment. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed
universe u v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Type v}
    {P : I → PathBoundary Γ} {Q : J → PathBoundary Δ} {S : L → PathBoundary Θ}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ} (f : Assignment P Q h) (r : Assignment Q S g)
    {F : FlatCodes.{u+1}} {N : PathCode F}
    {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}} (ρ : X ⟶ δ K)
    (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ)

variable (w : Maps N K I) (v : Maps N K J) {E : N.InductionAt} (D : N.Decoder E)

theorem Assignment.act_box :
    f.box.act ρ B ζ (PathCode.reflexivity D) (boxMaps ρ v) = boxMaps ρ (f.act ρ B ζ v) := by
  funext i
  exact eval_box ρ B ζ v D (f.value i)

theorem decoded_subst (m : PathTerm Γ I) :
    PathCode.decoded D ρ B ζ (boxMaps ρ v) (m.subst f).box =
      PathCode.decoded D ρ _ (Sub.act F ρ B ζ h) (boxMaps ρ (f.act ρ B ζ v)) m.box ∧
    PathCode.recovery D ρ B ζ (boxMaps ρ v) (m.subst f).box =
      PathCode.recovery D ρ _ (Sub.act F ρ B ζ h) (boxMaps ρ (f.act ρ B ζ v)) m.box := by
  rw [box_subst, ← f.act_box ρ B ζ v D]
  exact PathCode.decoded_subst D ρ m.box B ζ _ f.box

variable (C : γ → (K ⟶ F.codes)) (ξ : Env F ρ C Θ) (u : Maps N K L)
theorem Assignment.act_paste :
    f.act ρ _ (Sub.act F ρ C ξ g) (r.act ρ C ξ u) = (f.paste r).act ρ C ξ u := by
  funext i
  exact (eval_subst r ρ C ξ u (f.value i)).symm

variable {K' : Presheaf.Context.{u+1}} {X' : Ordinary.{u+1}} (π : X' ⟶ δ K')
    (k : K' ⟶ K) (j : X' ⟶ X) (e : j ≫ ρ = π ≫ delta k)

abbrev restrict (w : Maps N K I) : Maps N K' I := fun i => k ≫ w i

theorem Valid.pre (o : Valid ρ A η P w) :
    Valid π _ (Env.pre F ρ A π k j e η) P (restrict k w) := by
  intro i
  have t {a : Ty α} {x : Raw α V .crisp} (m : HasType Γ x a) :
      k ≫ (m.eval F ρ A η).val.app here =
        (m.eval F π _ (Env.pre F ρ A π k j e η)).val.app here :=
    NatTrans.congr_app (m.eval_pre F ρ A π k j e η).symm here
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (o i).1).trans (t (P i).left)),
    (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (o i).2).trans (t (P i).right))⟩

theorem eval_pre (m : PathTerm Γ I) :
    eval π _ (Env.pre F ρ A π k j e η) (restrict k w) m = k ≫ eval ρ A η w m := by
  cases m with
  | var => rfl
  | refl t =>
    have a := NatTrans.congr_app (t.eval_pre F ρ A π k j e η) here
    exact (congrArg (· ≫ N.marked.reflIndex) a).trans (Category.assoc _ _ _)

include e in
theorem box_pre :
    boxMaps π (restrict k w) = CodeTerm.restrict j (boxMaps ρ w) := by
  funext i
  change _ = j ≫ ρ ≫ delta (w i) ≫ leaf N
  rw [← Category.assoc, e, Category.assoc]
  rfl

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm

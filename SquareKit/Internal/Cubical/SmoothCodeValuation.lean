import SquareKit.Internal.Cubical.SmoothCodeTerm
import SquareKit.Internal.Cubical.SmoothCodeReflexivity

/-! Interpret a layer of Code declarations over a typed prefix.
Compute maps first and prove the equations over the endpoints separately. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z}
variable {I J L : Type v}
namespace CodeTerm
variable {P : I → Boundary Γ} {Q : J → Boundary Δ} {S : L → Boundary Θ}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)
open CategoryTheory Limits IndexedTree Points StageFilling Mixed
universe u
variable {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    (E : β → (K ⟶ F.codes)) (ζ : Env F ρ E Δ)
    {N : PathCode F} (R : Reflexivity N)
abbrev argsAt (c : Boundary Γ) := pair F ρ D η c.left c.right

theorem congr_args {c d : Boundary Γ} (t : c.Same d) :
    argsAt ρ D η c = argsAt ρ D η d := by
  cases t with
  | congr l r =>
    apply pullback.hom_ext
    · erw [argsAt, pair, pullback.lift_fst, argsAt, pair, pullback.lift_fst]
      exact endpoint_conv F ρ D η _ _ l
    · erw [argsAt, pair, pullback.lift_snd, argsAt, pair, pullback.lift_snd]
      exact endpoint_conv F ρ D η _ _ r

abbrev Maps (N : PathCode F) (X : Ordinary.{u+1}) (I : Type v) :=
  I → (X ⟶ N.code.outerCode.space)
variable (w : Maps N X I) (v : Maps N X J)
def Valid (P : I → Boundary Γ) (w : Maps N X I) :=
  ∀ i, w i ≫ N.code.outerCode.display = argsAt ρ D η (P i)

def eval : CodeTerm Γ I → (X ⟶ N.code.outerCode.space)
  | .var i => w i
  | .refl t => R.term ρ D η t

theorem eval_over (o : Valid ρ D η P w) (m : CodeTerm Γ I) :
    eval ρ D η R w m ≫ N.code.outerCode.display = argsAt ρ D η (m.boundary P) := by
  cases m with
  | var i => exact o i
  | refl t => exact R.term_over ρ D η t

def Assignment.act : Maps N X I :=
  fun i => eval ρ E ζ R v (f.value i)

theorem Assignment.valid (o : Valid ρ E ζ Q v) :
    Valid ρ _ (Sub.act F ρ E ζ h) P (f.act ρ E ζ R v) := by
  intro i
  refine (eval_over ρ E ζ R v o (f.value i)).trans ?_
  refine (congr_args ρ E ζ (f.typed i)).trans ?_
  exact pair_subst F ρ E ζ h (P i).left (P i).right

theorem eval_subst (m : CodeTerm Γ I) :
    eval ρ E ζ R v (m.subst f) =
      eval ρ _ (Sub.act F ρ E ζ h) R (f.act ρ E ζ R v) m := by
  cases m with
  | var => rfl
  | refl t => exact R.term_subst ρ t E ζ h

variable {B : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ B)
    (l : B ⟶ K) (j : Y ⟶ X) (e : j ≫ ρ = π ≫ delta l)
abbrev restrict (w : Maps N X I) : Maps N Y I := fun i => j ≫ w i

theorem Valid.pre (o : Valid ρ D η P w) :
    Valid π _ (Env.pre F ρ D π l j e η) P (restrict j w) := by
  intro i
  refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (o i)).trans ?_)
  exact (pair_pre F ρ D π l j e η (P i).left (P i).right).symm

theorem eval_pre (m : CodeTerm Γ I) :
    eval π _ (Env.pre F ρ D π l j e η) R (restrict j w) m = j ≫ eval ρ D η R w m := by
  cases m with
  | var => rfl
  | refl t =>
    change endpoint F _ _ _ t ≫ R.sectionMap = _
    rw [endpoint_pre]
    exact Category.assoc _ _ _

variable (H : γ → (K ⟶ F.codes)) (ξ : Env F ρ H Θ) (z : Maps N X L)
theorem Assignment.act_identity (P : I → Boundary Γ) :
    (Assignment.identity P).act ρ D η R w = w := rfl

theorem Assignment.act_paste :
    f.act ρ _ (Sub.act F ρ H ξ g) R (k.act ρ H ξ R z) =
      (f.paste k).act ρ H ξ R z := by
  funext i
  exact (eval_subst k ρ H ξ R z (f.value i)).symm

theorem eval_paste (m : CodeTerm Γ I) :
    eval ρ H ξ R z ((m.subst f).subst k) = eval ρ H ξ R z (m.subst (f.paste k)) :=
  congrArg (eval ρ H ξ R z) (paste f k m)
end CodeTerm
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

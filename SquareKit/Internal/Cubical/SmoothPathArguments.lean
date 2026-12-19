import SquareKit.Internal.Cubical.SmoothPathSubstitution

/-! Read the type, both endpoints and the path from a typed argument.
Agreement on the path map forces agreement on the other coordinates. -/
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

structure Arguments (N : PathCode F) (K : Presheaf.Context.{u+1}) where
  name : K ⟶ F.codes
  left : K ⟶ F.total.obj here
  right : K ⟶ F.total.obj here
  path : K ⟶ (paths N.t N.ends).obj here
  typed : left ≫ F.family.app here = name
  start : path ≫ first N = left
  finish : path ≫ second N = right

theorem Arguments.ext (a b : Arguments N K) (t : a.path = b.path) : a = b := by
  have l := a.start.symm.trans ((congrArg (· ≫ first N) t).trans b.start)
  have r := a.finish.symm.trans ((congrArg (· ≫ second N) t).trans b.finish)
  have u := a.typed.symm.trans ((congrArg (· ≫ F.family.app here) l).trans b.typed)
  cases a
  cases b
  congr

variable (w : Maps N K I) (v : Maps N K J)
    (o' : Valid ρ B ζ Q v) (m : PathTerm Γ I)

def arguments (o : Valid ρ A η P w) (m : PathTerm Γ I) : Arguments N K :=
  let c := m.boundary P
  ⟨c.ty.eval F A, (c.left.eval F ρ A η).val.app here, (c.right.eval F ρ A η).val.app here,
    eval ρ A η w m, NatTrans.congr_app (c.left.eval F ρ A η).property here,
    (eval_over ρ A η w o m).1, (eval_over ρ A η w o m).2⟩

theorem arguments_subst :
    arguments ρ B ζ v o' (m.subst f) =
      arguments ρ _ (Sub.act F ρ B ζ h) (f.act ρ B ζ v) (f.valid ρ B ζ v o') m :=
  Arguments.ext _ _ (eval_subst f ρ B ζ v m)

variable (C : γ → (K ⟶ F.codes)) (ξ : Env F ρ C Θ) (u : Maps N K L)
    (t : Valid ρ C ξ S u)
theorem arguments_paste :
    let η' := Sub.act F ρ C ξ g
    let v' := r.act ρ C ξ u
    let o₀ := r.valid ρ C ξ u t
    arguments ρ _ (Sub.act F ρ _ η' h) (f.act ρ _ η' v') (f.valid ρ _ η' v' o₀) m =
      arguments ρ _ (Sub.act F ρ C ξ (h.paste g)) ((f.paste r).act ρ C ξ u)
        ((f.paste r).valid ρ C ξ u t) m := by
  intro η' v' o₀
  rw [← arguments_subst f ρ _ η' v' o₀ m, ← arguments_subst (f.paste r) ρ C ξ u t m]
  exact (arguments_subst r ρ C ξ u t (m.subst f)).symm.trans
    (congrArg (arguments ρ C ξ u t) (paste f r m))

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm

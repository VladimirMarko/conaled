import SquareKit.Internal.Cubical.SmoothPathTerm
import SquareKit.Internal.Cubical.SmoothOpenDecode

/-! A crisp path argument is a map of point contexts. Check
both projections before weakening to the ordinary context. -/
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

abbrev Maps (N : PathCode F) (K : Presheaf.Context.{u+1}) (I : Type v) :=
  I → (K ⟶ (paths N.t N.ends).obj here)

abbrev index (N : PathCode F) := (proj N.t N.ends).app here
abbrev first (N : PathCode F) := index N ≫ N.q.app here
abbrev second (N : PathCode F) := index N ≫ N.l.app here

def Over (N : PathCode F) (z : K ⟶ (paths N.t N.ends).obj here) (c : PathBoundary Γ) :=
  z ≫ first N = (c.left.eval F ρ A η).val.app here ∧
  z ≫ second N = (c.right.eval F ρ A η).val.app here

def Valid (P : I → PathBoundary Γ) (w : Maps N K I) := ∀ i, Over ρ A η N (w i) (P i)

variable (w : Maps N K I) (v : Maps N K J)

def eval : PathTerm Γ I → (K ⟶ (paths N.t N.ends).obj here)
  | .var i => w i
  | .refl t => (t.eval F ρ A η).val.app here ≫ N.marked.reflIndex

theorem first_refl (N : PathCode F) : N.marked.reflIndex ≫ first N = 𝟙 _ :=
  N.marked.diagonal

theorem second_refl (N : PathCode F) : N.marked.reflIndex ≫ second N = 𝟙 _ := by
  have p : N.marked.reflIndex ≫ index N = N.x.app here :=
    NatTrans.congr_app N.marked.refl_over here
  erw [second, ← Category.assoc, p]
  exact (NatTrans.congr_app N.center here).trans
    (NatTrans.congr_app (Flat.raw_eval_id F.total) here)

theorem eval_over (o : Valid ρ A η P w) (m : PathTerm Γ I) :
    Over ρ A η N (eval ρ A η w m) (m.boundary P) := by
  cases m with
  | var i => exact o i
  | refl t =>
    constructor
    · exact (Category.assoc _ _ _).trans ((congrArg ((t.eval F ρ A η).val.app here ≫ ·)
        (first_refl N)).trans (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg ((t.eval F ρ A η).val.app here ≫ ·)
        (second_refl N)).trans (Category.comp_id _))

def Assignment.act : Maps N K I := fun i => eval ρ B ζ v (f.value i)

theorem Assignment.valid (o : Valid ρ B ζ Q v) :
    Valid ρ _ (Sub.act F ρ B ζ h) P (f.act ρ B ζ v) := by
  intro i
  have a := eval_over ρ B ζ v o (f.value i)
  have c := f.typed i
  have d {x y : PathBoundary Δ} (e : x.Same y) (z : K ⟶ (paths N.t N.ends).obj here)
      (k : Over ρ B ζ N z x) : Over ρ B ζ N z y := by
    cases e with
    | congr l r =>
      exact ⟨k.1.trans (NatTrans.congr_app (l.sound F ρ B ζ) here),
        k.2.trans (NatTrans.congr_app (r.sound F ρ B ζ) here)⟩
  have b := d c _ a
  exact ⟨b.1.trans (NatTrans.congr_app ((P i).left.eval_subst F ρ B ζ h) here),
    b.2.trans (NatTrans.congr_app ((P i).right.eval_subst F ρ B ζ h) here)⟩

theorem eval_subst (m : PathTerm Γ I) :
    eval ρ B ζ v (m.subst f) = eval ρ _ (Sub.act F ρ B ζ h) (f.act ρ B ζ v) m := by
  cases m with
  | var => rfl
  | refl t => exact congrArg (· ≫ N.marked.reflIndex) (NatTrans.congr_app (t.eval_subst F ρ B ζ h) here)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm

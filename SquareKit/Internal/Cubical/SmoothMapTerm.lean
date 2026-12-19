import SquareKit.Internal.Cubical.SmoothMapWord
import SquareKit.Internal.Cubical.SmoothFlatLaws

/-! Interpret every crisp function over the crisp base before giving
the ordinary context. Substitution acts on the functor and the terms. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
open CategoryTheory IndexedTree Points StageFilling
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {A B : C} {i : Zone} {a : Ty}
    {K L : Presheaf.Context.{l}} {X : Ordinary.{l}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    (M : C ⥤ Over (δ K)) (P : ∀ A, LocalOperations (M.obj A).hom)

theorem over (f : A ⟶ B) :
    (M.map f).left ≫ (M.obj B).hom = (M.obj A).hom ≫ delta (𝟙 K) :=
  (Over.w (M.map f)).trans (Category.comp_id _).symm

abbrev Valuation (Γ : C → Variables.{u}) (M : C ⥤ Over (δ K)) (σ : L ⟶ K) (ρ : X ⟶ δ L) :=
  ∀ A, Env (Γ A) (M.obj A).hom σ ρ

variable (γ : Valuation Γ M σ ρ)

def Term.eval (P : ∀ A, LocalOperations (M.obj A).hom) (γ : Valuation Γ M σ ρ) {A i a} : Term Γ A i a → ValueAt (M.obj A).hom σ ρ i a
  | .var x => γ _ x
  | .weaken t => ⟨ρ ≫ (t.eval P γ).val, (Category.assoc _ _ _).trans
      (congrArg (ρ ≫ ·) (t.eval P γ).property)⟩
  | .box t => ⟨introMap _ (t.eval P γ).val, box_over σ (t.eval P γ).property⟩
  | .boxFlat t => ⟨introMap (display _) (t.eval P γ).val, box_over σ (t.eval P γ).property⟩
  | .counit t => ⟨(t.eval P γ).val ≫ exit (P _), by
      erw [Category.assoc, exit_over]; exact (t.eval P γ).property⟩
  | .counitFlat t => ⟨(t.eval P γ).val ≫ exit (imageOps (lawful (P _).lawful)), by
      erw [Category.assoc, exit_over]; exact (t.eval P γ).property⟩
  | .duplicate t => ⟨(t.eval P γ).val ≫ Flat.duplicate ((M.obj _).hom.app here), by
      erw [Category.assoc, duplicate_over]; exact (t.eval P γ).property⟩
  | .apply f t => ⟨(t.eval P γ).val ≫ (M.map f).left, by
      erw [Category.assoc, Over.w]; exact (t.eval P γ).property⟩
  | .map f t => ⟨(t.eval P γ).val ≫ onMap (over M f), by
      erw [Category.assoc, onMap_over, ← Category.assoc, (t.eval P γ).property]⟩

theorem eval_embed (t : Expr (Γ A) i a) :
    (embed Γ A t).eval M P γ = t.eval (P A) (γ A) := by
  induction t <;> simp only [embed, Term.eval, Expr.eval, *]

variable {F : C ⥤ D} (r : Assignment Γ Δ F)
    (N : D ⥤ Over (δ K)) (Q : ∀ A, LocalOperations (N.obj A).hom)
    (η : Valuation Δ N σ ρ)

def act : Valuation Γ (F ⋙ N) σ ρ := fun _ {_ _} x => (r x).eval N Q η

theorem Term.eval_subst (t : Term Γ A i a) :
    (t.subst r).eval N Q η = t.eval (F ⋙ N) (fun A => Q (F.obj A)) (act r N Q η) := by
  induction t <;> simp only [subst, eval, act, *] <;> rfl

variable {J : Presheaf.Context.{l}} {Y : Ordinary.{l}} {π : Y ⟶ δ J}
    (k : J ⟶ L) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k)

def precompose (e : f ≫ ρ = π ≫ delta k) : Valuation Γ M (k ≫ σ) π :=
  fun A => pre (γ A) k f e

theorem Term.eval_pre (t : Term Γ A i a) :
    (t.eval M P (precompose M γ k f e)).val = change π ρ k f i ≫ (t.eval M P γ).val := by
  induction t with
  | var => rfl
  | weaken t ih =>
    change π ≫ (t.eval M P (precompose M γ k f e)).val = f ≫ ρ ≫ (t.eval M P γ).val
    erw [ih, ← Category.assoc f, e, Category.assoc]
    rfl
  | box t ih | boxFlat t ih | counit t ih | counitFlat t ih | duplicate t ih
  | apply _ t ih | map _ t ih =>
    simp only [eval, ih]
    rfl

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped

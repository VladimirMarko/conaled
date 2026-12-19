import SquareKit.Internal.Cubical.SmoothFlatSource

/-! Ordinary and crisp terms indexed by types and crisp functions.
A category of words allows a substitution to replace generators by
composites. Term variables may themselves be replaced by applications. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped
open CategoryTheory
universe u v w
variable {C D E : Type v} [Category.{w} C] [Category.{w} D] [Category.{w} E]

inductive Term (Γ : C → Variables.{u}) : C → Zone → Ty → Type (max u v w) where
  | var {A i a} : Γ A i a → Term Γ A i a
  | weaken {A a} : Term Γ A .crisp a → Term Γ A .ordinary a
  | box {A} : Term Γ A .crisp .atom → Term Γ A .crisp .flat
  | boxFlat {A} : Term Γ A .crisp .flat → Term Γ A .crisp .twice
  | counit {A i} : Term Γ A i .flat → Term Γ A i .atom
  | counitFlat {A i} : Term Γ A i .twice → Term Γ A i .flat
  | duplicate {A i} : Term Γ A i .flat → Term Γ A i .twice
  | apply {A B i} : (A ⟶ B) → Term Γ A i .atom → Term Γ B i .atom
  | map {A B i} : (A ⟶ B) → Term Γ A i .flat → Term Γ B i .flat

variable {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {Θ : E → Variables.{u}}
    {A : C} {i : Zone} {a : Ty} {F : C ⥤ D} {G : D ⥤ E}

def embed (Γ : C → Variables.{u}) (A : C) {i a} : Expr (Γ A) i a → Term Γ A i a
  | .var x => .var x
  | .weaken t => .weaken (embed Γ A t)
  | .box t => .box (embed Γ A t)
  | .boxFlat t => .boxFlat (embed Γ A t)
  | .counit t => .counit (embed Γ A t)
  | .counitFlat t => .counitFlat (embed Γ A t)
  | .duplicate t => .duplicate (embed Γ A t)

abbrev Assignment (Γ : C → Variables.{u}) (Δ : D → Variables.{u}) (F : C ⥤ D) :=
  ∀ {A i a}, Γ A i a → Term Δ (F.obj A) i a

def Term.subst (r : Assignment Γ Δ F) {A i a} : Term Γ A i a → Term Δ (F.obj A) i a
  | .var x => r x
  | .weaken t => .weaken (t.subst r)
  | .box t => .box (t.subst r)
  | .boxFlat t => .boxFlat (t.subst r)
  | .counit t => .counit (t.subst r)
  | .counitFlat t => .counitFlat (t.subst r)
  | .duplicate t => .duplicate (t.subst r)
  | .apply f t => .apply (F.map f) (t.subst r)
  | .map f t => .map (F.map f) (t.subst r)

def identity (Γ : C → Variables.{u}) : Assignment Γ Γ (𝟭 C) := fun x => .var x

def paste (r : Assignment Γ Δ F) (s : Assignment Δ Θ G) : Assignment Γ Θ (F ⋙ G) :=
  fun x => (r x).subst s

theorem Term.unit (m : Term Γ A i a) : m.subst (identity Γ) = m := by
  induction m <;> simp [subst, identity, *]

theorem Term.comp (m : Term Γ A i a) (r : Assignment Γ Δ F) (s : Assignment Δ Θ G) :
    (m.subst r).subst s = m.subst (paste r s) := by
  induction m <;> simp [subst, paste, *]

theorem embed_subst (r : ∀ A, Sub (Γ A) (Δ (F.obj A))) (t : Expr (Γ A) i a) :
    (embed Γ A t).subst (F := F) (Δ := Δ) (fun {B _ _} x => embed Δ _ (r B x)) =
      embed Δ _ (t.subst (r A)) := by
  induction t <;> simp [embed, Term.subst, Expr.subst, *]

end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped

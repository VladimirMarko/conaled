import SquareKit.Internal.Cubical.SmoothCodeBoundary
import SquareKit.Internal.Cubical.SmoothOpenCode

/-! Crisp endpoints for a path declaration and their image under box. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z}
structure PathBoundary (Γ : Context α V) where
  ty : Ty α
  x : Raw α V .crisp
  y : Raw α V .crisp
  left : HasType Γ x ty
  right : HasType Γ y ty

namespace PathBoundary
variable {a : Ty α} {x y : Raw α V .crisp}
abbrev ofTerms (m : HasType Γ x a) (n : HasType Γ y a) : PathBoundary Γ := ⟨a, x, y, m, n⟩

def subst (h : σ.Typed Γ Δ) (c : PathBoundary Γ) : PathBoundary Δ :=
  ofTerms (c.left.subst h) (c.right.subst h)

theorem ext (c d : PathBoundary Γ) (a : c.ty = d.ty) (l : c.x = d.x) (r : c.y = d.y) : c = d := by
  cases c; cases d
  cases a; cases l; cases r
  congr <;> exact Subsingleton.elim _ _

variable (h : σ.Typed Γ Δ) (g : τ.Typed Δ Θ)
theorem paste (c : PathBoundary Γ) :
    (c.subst h).subst g = c.subst (h.paste g) :=
  ext _ _ (Ty.paste _ _ _) (Raw.paste _ _ _) (Raw.paste _ _ _)

theorem unit (c : PathBoundary Γ) : c.subst (Boundary.identity Γ) = c :=
  ext _ _ (Ty.unit _) (Raw.unit _) (Raw.unit _)

inductive Same : PathBoundary Γ → PathBoundary Γ → Prop where
  | congr {a : Ty α} {x y r s : Raw α V .crisp}
      {m : HasType Γ x a} {n : HasType Γ y a}
      {p : HasType Γ r a} {q : HasType Γ s a} :
      Conv m p → Conv n q → Same (ofTerms m n) (ofTerms p q)

variable {c d e : PathBoundary Γ}
theorem Same.refl (c : PathBoundary Γ) : Same c c := .congr (.refl c.left) (.refl c.right)

theorem Same.symm (u : Same c d) : Same d c := by
  cases u with
  | congr l r => exact .congr l.symm r.symm

theorem Same.trans (u : Same c d) (v : Same d e) : Same c e := by
  cases u with
  | congr l r =>
    cases v with
    | congr p q => exact .congr (l.trans p) (r.trans q)

theorem Same.subst (u : Same c d) : Same (c.subst h) (d.subst h) := by
  cases u with
  | congr l r => exact .congr (l.subst h) (r.subst h)

def box (c : PathBoundary Γ) : Boundary Γ := .ofTerms (boxed c.left) (boxed c.right)

theorem box_subst (c : PathBoundary Γ) : (c.subst h).box = c.box.subst h := rfl

theorem Same.box (u : Same c d) : c.box.Same d.box := by
  cases u with
  | congr l r => exact .congr l.box.weaken r.box.weaken
end PathBoundary
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

import SquareKit.Internal.Cubical.SmoothCrispSyntax

/-! The two arguments in a declaration of Code are typed over the
preceding context. Conversion on them is the source congruence. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z}
structure Boundary (Γ : Context α V) where
  ty : Ty α
  x : Raw α V .ordinary
  y : Raw α V .ordinary
  left : HasType Γ x ty.flat
  right : HasType Γ y ty.flat

namespace Boundary
variable {a : Ty α} {x y : Raw α V .ordinary}
abbrev ofTerms (m : HasType Γ x a.flat) (n : HasType Γ y a.flat) : Boundary Γ := ⟨a, x, y, m, n⟩

def subst (h : σ.Typed Γ Δ) (c : Boundary Γ) : Boundary Δ :=
  ofTerms (c.left.subst h) (c.right.subst h)

theorem ext (c d : Boundary Γ) (a : c.ty = d.ty) (l : c.x = d.x) (r : c.y = d.y) : c = d := by
  cases c; cases d
  cases a; cases l; cases r
  congr <;> exact Subsingleton.elim _ _

variable (h : σ.Typed Γ Δ) (g : τ.Typed Δ Θ)
theorem paste (c : Boundary Γ) :
    (c.subst h).subst g = c.subst (h.paste g) :=
  ext _ _ (Ty.paste _ _ _) (Raw.paste _ _ _) (Raw.paste _ _ _)

def identity (Γ : Context α V) : Sub.id.Typed Γ Γ := by
  intro i y
  erw [Ty.unit]
  exact .var y

theorem unit (c : Boundary Γ) : c.subst (identity Γ) = c :=
  ext _ _ (Ty.unit _) (Raw.unit _) (Raw.unit _)

inductive Same : Boundary Γ → Boundary Γ → Prop where
  | congr {a : Ty α} {x y r s : Raw α V .ordinary}
      {m : HasType Γ x a.flat} {n : HasType Γ y a.flat}
      {p : HasType Γ r a.flat} {q : HasType Γ s a.flat} :
      Conv m p → Conv n q → Same (ofTerms m n) (ofTerms p q)

variable {c d e : Boundary Γ}
theorem Same.refl (c : Boundary Γ) : Same c c := .congr (.refl c.left) (.refl c.right)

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
end Boundary
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

import SquareKit.Internal.Cubical.SmoothCodeBoundary

/-! Ordinary Code variables and code-refl. A simultaneous substitution
checks each assigned term against the substituted endpoints. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z}
variable {I J L : Type v}
inductive CodeTerm (Γ : Context α V) (I : Type v) where
  | var (i : I)
  | refl {a : Ty α} {x : Raw α V .ordinary} (m : HasType Γ x a.flat)

namespace CodeTerm
def boundary (P : I → Boundary Γ) : CodeTerm Γ I → Boundary Γ
  | .var i => P i
  | .refl m => .ofTerms m m

structure Assignment (P : I → Boundary Γ) (Q : J → Boundary Δ) (h : σ.Typed Γ Δ) where
  value : I → CodeTerm Δ J
  typed : ∀ i, Boundary.Same ((value i).boundary Q) ((P i).subst h)

variable {P : I → Boundary Γ} {Q : J → Boundary Δ} {S : L → Boundary Θ}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)

def subst : CodeTerm Γ I → CodeTerm Δ J
  | .var i => f.value i
  | .refl m => .refl (m.subst h)

theorem typed (m : CodeTerm Γ I) :
    Boundary.Same ((m.subst f).boundary Q) ((m.boundary P).subst h) := by
  cases m with
  | var i => exact f.typed i
  | refl m => exact .refl _

def Assignment.paste : Assignment P S (h.paste g) where
  value i := (f.value i).subst k
  typed i := by
    rw [← Boundary.paste]
    exact (CodeTerm.typed k (f.value i)).trans ((f.typed i).subst g)

private theorem refl_eq {a b : Ty α} {x y : Raw α V .ordinary}
    (m : HasType Γ x a.flat) (n : HasType Γ y b.flat) (u : a = b) (v : x = y) :
    CodeTerm.refl (I := I) m = .refl n := by
  subst b
  subst y
  rw [Subsingleton.elim m n]

theorem paste (m : CodeTerm Γ I) : (m.subst f).subst k = m.subst (f.paste k) := by
  cases m with
  | var i => rfl
  | refl => exact refl_eq _ _ (Ty.paste _ _ _) (Raw.paste _ _ _)

def Assignment.identity (P : I → Boundary Γ) : Assignment P P (Boundary.identity Γ) where
  value := .var
  typed i := by rw [Boundary.unit]; exact .refl _

theorem unit (P : I → Boundary Γ) (m : CodeTerm Γ I) : m.subst (Assignment.identity P) = m := by
  cases m with
  | var i => rfl
  | refl => exact refl_eq _ _ (Ty.unit _) (Raw.unit _)

end CodeTerm
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

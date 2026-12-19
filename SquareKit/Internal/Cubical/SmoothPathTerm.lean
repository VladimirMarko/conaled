import SquareKit.Internal.Cubical.SmoothPathBoundary
import SquareKit.Internal.Cubical.SmoothCodeTerm

/-! Crisp paths and simultaneous assignments. Boxing sends them to
ordinary Code terms and assignments and commutes with substitution. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z}
variable {I J L : Type v}
inductive PathTerm (Γ : Context α V) (I : Type v) where
  | var (i : I)
  | refl {a : Ty α} {x : Raw α V .crisp} (m : HasType Γ x a)

namespace PathTerm
def boundary (P : I → PathBoundary Γ) : PathTerm Γ I → PathBoundary Γ
  | .var i => P i
  | .refl m => .ofTerms m m

structure Assignment (P : I → PathBoundary Γ) (Q : J → PathBoundary Δ) (h : σ.Typed Γ Δ) where
  value : I → PathTerm Δ J
  typed : ∀ i, PathBoundary.Same ((value i).boundary Q) ((P i).subst h)

variable {P : I → PathBoundary Γ} {Q : J → PathBoundary Δ} {S : L → PathBoundary Θ}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)

def subst : PathTerm Γ I → PathTerm Δ J
  | .var i => f.value i
  | .refl m => .refl (m.subst h)

theorem typed (m : PathTerm Γ I) :
    PathBoundary.Same ((m.subst f).boundary Q) ((m.boundary P).subst h) := by
  cases m with
  | var i => exact f.typed i
  | refl m => exact .refl _

def Assignment.paste : Assignment P S (h.paste g) where
  value i := (f.value i).subst k
  typed i := by
    rw [← PathBoundary.paste]
    exact (PathTerm.typed k (f.value i)).trans ((f.typed i).subst g)

theorem refl_eq {a b : Ty α} {x y : Raw α V .crisp}
    (m : HasType Γ x a) (n : HasType Γ y b) (u : a = b) (v : x = y) :
    PathTerm.refl (I := I) m = .refl n := by
  subst b
  subst y
  rw [Subsingleton.elim m n]

theorem paste (m : PathTerm Γ I) : (m.subst f).subst k = m.subst (f.paste k) := by
  cases m with
  | var i => rfl
  | refl => exact refl_eq _ _ (Ty.paste _ _ _) (Raw.paste _ _ _)

def Assignment.identity (P : I → PathBoundary Γ) : Assignment P P (Boundary.identity Γ) where
  value := .var
  typed i := by rw [PathBoundary.unit]; exact .refl _

theorem unit (P : I → PathBoundary Γ) (m : PathTerm Γ I) : m.subst (Assignment.identity P) = m := by
  cases m with
  | var i => rfl
  | refl => exact refl_eq _ _ (Ty.unit _) (Raw.unit _)

def box : PathTerm Γ I → CodeTerm Γ I
  | .var i => .var i
  | .refl m => .refl (boxed m)

theorem box_boundary (P : I → PathBoundary Γ) (m : PathTerm Γ I) :
    m.box.boundary (fun i => (P i).box) = (m.boundary P).box := by
  cases m <;> rfl

def Assignment.box : CodeTerm.Assignment (fun i => (P i).box) (fun i => (Q i).box) h where
  value i := (f.value i).box
  typed i := by
    rw [box_boundary, ← PathBoundary.box_subst]
    exact (f.typed i).box

theorem box_subst (m : PathTerm Γ I) : (m.subst f).box = m.box.subst f.box := by
  cases m <;> rfl

end PathTerm
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

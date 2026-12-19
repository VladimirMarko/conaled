import SquareKit.Internal.Cubical.SmoothOrdinaryTerm
import SquareKit.Internal.Cubical.SmoothPathTerm

/-! Add crisp path variables to the ordinary grammar. Only a crisp
path assignment can replace the boxed variables. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
universe v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Kind → Type v} {s : Kind}
    {U U' U'' : Type v} {P : U → PathBoundary Γ} {Q : U' → PathBoundary Δ}
    {S : U'' → PathBoundary Θ} {M : Declarations Γ I} {O : Declarations Δ J}
    {T : Declarations Θ L} {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}

abbrev WithPaths (I : Kind → Type v) (U : Type v) : Kind → Type v
  | .code => I .code ⊕ U
  | .path => I .path

def declarations (M : Declarations Γ I) (P : U → PathBoundary Γ) :
    Declarations Γ (WithPaths I U)
  | .code => Sum.elim (M .code) (fun i => (P i).box)
  | .path => M .path

def boxPath (I : Kind → Type v) : PathTerm Γ U → Term Γ (WithPaths I U) .code
  | .var i => .var (.inr i)
  | .refl m => .refl .code (boxed m)

theorem boxPath_boundary (M : Declarations Γ I) (P : U → PathBoundary Γ) (t : PathTerm Γ U) :
    (boxPath I t).boundary (declarations M P) = (t.boundary P).box := by cases t <;> rfl

theorem boxPath_ne_var (i : I .code) (t : PathTerm Γ U) :
    boxPath I t ≠ .var (.inl i) := by cases t <;> simp [boxPath]

theorem boxPath_ne_encode (p : Term Γ (WithPaths I U) .path) (t : PathTerm Γ U) :
    boxPath I t ≠ p.encode := by cases t <;> simp [boxPath]

structure MixedAssignment (M : Declarations Γ I) (P : U → PathBoundary Γ)
    (O : Declarations Δ J) (Q : U' → PathBoundary Δ) (h : σ.Typed Γ Δ) where
  crisp : PathTerm.Assignment P Q h
  ordinary : Assignment (declarations M P) (declarations O Q) h
  on_box : ∀ i, ordinary.value .code (.inr i) = boxPath J (crisp.value i)

namespace MixedAssignment
variable (f : MixedAssignment M P O Q h) (k : MixedAssignment O Q T S g)

def make (r : PathTerm.Assignment P Q h)
    (v : ∀ s, I s → Term Δ (WithPaths J U') s)
    (e : ∀ s i, Boundary.Same ((v s i).boundary (declarations O Q)) ((M s i).subst h)) :
    MixedAssignment M P O Q h where
  crisp := r
  ordinary := {
    value := fun s => match s with
      | .code => Sum.elim (v .code) (fun i => boxPath J (r.value i))
      | .path => v .path
    typed := by
      intro s i
      cases s with
      | path => exact e .path i
      | code =>
        cases i with
        | inl i => exact e .code i
        | inr i =>
          change Boundary.Same ((boxPath J (r.value i)).boundary (declarations O Q)) ((P i).box.subst h)
          rw [boxPath_boundary, ← PathBoundary.box_subst]
          exact (r.typed i).box }
  on_box _ := rfl

theorem box_subst (t : PathTerm Γ U) :
    (boxPath I t).subst f.ordinary = boxPath J (t.subst f.crisp) := by
  cases t with
  | var i => exact f.on_box i
  | refl => rfl

def identity (M : Declarations Γ I) (P : U → PathBoundary Γ) :
    MixedAssignment M P M P (Boundary.identity Γ) where
  crisp := PathTerm.Assignment.identity P
  ordinary := Assignment.identity _
  on_box _ := rfl

def paste : MixedAssignment M P T S (h.paste g) where
  crisp := f.crisp.paste k.crisp
  ordinary := f.ordinary.paste k.ordinary
  on_box i := (congrArg (Term.subst k.ordinary) (f.on_box i)).trans (k.box_subst _)

theorem reject (i : U) (p : Term Δ (WithPaths J U') .path) :
    f.ordinary.value .code (.inr i) ≠ p.encode := by
  rw [f.on_box]
  exact boxPath_ne_encode _ _

end MixedAssignment
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

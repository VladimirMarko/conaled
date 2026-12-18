import Applications.Containers.Abstraction
import Applications.Containers.OpenTerm

/-! Interpret a telescope by a nested dependent sum. An open body is a
section of its goal family. The host checks the residual obligation. -/
namespace Applications.Containers.Telescope
open SquareKit.DependentTheoryMaps Abstraction
universe u
abbrev Body (Γ : Type) (goal : Γ → Sort u) := (γ : Γ) → goal γ

variable {Γ Δ Θ A : Type} {B : A → Type} {goal : Γ → Sort u}

def pull (t : Body Γ goal) (σ : Δ → Γ) : Body Δ (goal ∘ σ) := fun d => t (σ d)

theorem pull_id (t : Body Γ goal) : pull t id = t := rfl

theorem pull_comp (t : Body Γ goal) (σ : Δ → Γ) (τ : Θ → Δ) :
    pull (pull t σ) τ = pull t (σ ∘ τ) := rfl

/-- An open first argument leaves the ambient parameters in scope. -/
def partialApply {G : Sigma B → Sort u} (t : Body (Sigma B) G) (a : Γ → A) :
    Body (Σ γ, B (a γ)) (fun p => G ⟨a p.1,p.2⟩) :=
  pull t (fun p : Σ γ, B (a γ) => ⟨a p.1,p.2⟩)

def supply {G : Sigma B → Sort u} (t : Body (Sigma B) G) (a : A) :
    Body (B a) (fun b => G ⟨a,b⟩) := pull t (Sigma.mk a)

theorem finish {G : Sigma B → Sort u} (t : Body (Sigma B) G) (a : Γ → A)
    (b : ∀ γ, B (a γ)) :
    pull (partialApply t a) (fun γ => ⟨γ,b γ⟩) = pull t (fun γ => ⟨a γ,b γ⟩) :=
  pull_comp t (fun p : Σ γ, B (a γ) => ⟨a p.1,p.2⟩) (fun γ => ⟨γ,b γ⟩)

noncomputable section
variable {S : Signature} {V : Type} {n : ℕ}

/-- A single shape with one position per free name. Occurrence linearity
of a body is an additional property, expressed by OpenTerm.Exact. -/
def names (A : Type) : Container := ⟨Unit,fun _ => A⟩

def instantiate (t : Expr S A) (c : Higher.Frame A V n) :
    Body (Fin n → V) (fun _ => Expr S V) := fun v =>
  t.rename (Higher.fill c v)

theorem application (t : Expr S A) (c : Higher.Frame A V n) (v : Fin n → V) :
    instantiate t c v = t.rename (applyAll (names A) n
      ((frames (names A) V n).symm ⟨(),c⟩) v).2 := by
  rw [apply_frames,Equiv.apply_symm_apply]
  rfl

end
end Applications.Containers.Telescope

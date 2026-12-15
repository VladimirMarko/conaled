import Mathlib.Data.PFunctor.Univariate.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum

/-! Linear container maps and the universal one-hole context.
A position equivalence points forward. Its inverse reads the source labels. -/
namespace Applications.Containers
abbrev Container := PFunctor.{0,0}

abbrev Linear (P Q : Container) := (s : P.A) → Σ t : Q.A, P.B s ≃ Q.B t

variable {P Q R : Container} {X Y : Type}

def ident (P : Container) : Linear P P := fun s => ⟨s, Equiv.refl _⟩

def thenMap (f : Linear P Q) (g : Linear Q R) : Linear P R :=
  fun s => ⟨(g (f s).1).1, (f s).2.trans (g (f s).1).2⟩

def run (f : Linear P Q) (x : P.Obj X) : Q.Obj X :=
  ⟨(f x.1).1, x.2 ∘ (f x.1).2.symm⟩

theorem run_then (f : Linear P Q) (g : Linear Q R) (x : P.Obj X) :
    run (thenMap f g) x = run g (run f x) := rfl

theorem run_natural (f : Linear P Q) (k : X → Y) (x : P.Obj X) :
    run f (P.map k x) = Q.map k (run f x) := rfl

/-- Multiplication by the variable adds one distinguished position. -/
def extra (P : Container) : Container := ⟨P.A, fun s => Option (P.B s)⟩

def extend (f : Linear P Q) : Linear (extra P) (extra Q) :=
  fun s => ⟨(f s).1, Equiv.optionCongr (f s).2⟩

def D (Q : Container) : Container :=
  ⟨Σ t : Q.A, Q.B t, fun z => {q : Q.B z.1 // q ≠ z.2}⟩

noncomputable section
open Classical

/-- Split the image of the added position from the remaining bijection. -/
def split (A B : Type) : (Option A ≃ B) ≃ (Σ b : B, A ≃ {q : B // q ≠ b}) :=
  (Equiv.sigmaFiberEquiv (fun e : Option A ≃ B => e none)).symm.trans
    (Equiv.sigmaCongrRight fun b => Equiv.optionSubtype b)

def transpose (P Q : Container) : Linear (extra P) Q ≃ Linear P (D Q) :=
  Equiv.piCongrRight fun s =>
    (Equiv.sigmaCongrRight fun t => split (P.B s) (Q.B t)).trans
      (Equiv.sigmaAssoc (fun t p => P.B s ≃ {q : Q.B t // q ≠ p})).symm

def plug (Q : Container) : Linear (extra (D Q)) Q :=
  fun z => ⟨z.1, Equiv.optionSubtypeNe z.2⟩

theorem factor (f : Linear P (D Q)) :
    (transpose P Q).symm f = thenMap (extend f) (plug Q) := by
  funext s
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Equiv.ext
  intro i
  cases i <;> rfl

theorem universal (g : Linear (extra P) Q) (f : Linear P (D Q)) :
    thenMap (extend f) (plug Q) = g ↔ f = transpose P Q g := by
  rw [← factor, Equiv.symm_apply_eq]

theorem natural_left (f : Linear R P) (g : Linear (extra P) Q) :
    transpose R Q (thenMap (extend f) g) = thenMap f (transpose P Q g) := by
  symm
  apply (universal _ _).mp
  conv => rhs; rw [← (transpose P Q).symm_apply_apply g, factor]
  funext s
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Equiv.ext
  intro i
  cases i <;> rfl

def derive (g : Linear Q R) : Linear (D Q) (D R) :=
  transpose _ _ (thenMap (plug Q) g)

theorem natural_right (g : Linear (extra P) Q) (k : Linear Q R) :
    transpose P R (thenMap g k) = thenMap (transpose P Q g) (derive k) := by
  conv => lhs; rw [← (transpose P Q).symm_apply_apply g, factor]
  exact natural_left _ (thenMap (plug Q) k)

theorem derive_ident (Q : Container) : derive (ident Q) = ident (D Q) := by
  symm
  apply (universal _ _).mp
  funext s
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Equiv.ext
  intro i
  cases i <;> rfl

theorem derive_then (f : Linear P Q) (g : Linear Q R) :
    derive (thenMap f g) = thenMap (derive f) (derive g) :=
  natural_right (thenMap (plug P) f) g

end
end Applications.Containers

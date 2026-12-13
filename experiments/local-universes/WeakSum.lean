import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card

/-! Strict substitution for dependent packets and comparison with a context-sensitive layout. -/
namespace Packet
universe u

section Families
variable {Γ Δ : Type u} (A B : Γ → Type u)

/-- Full comprehension for families. Every map over the base comes from
exactly one fiberwise function. -/
def comprehension :
    (∀ x, A x → B x) ≃ {f : Sigma A → Sigma B // ∀ a, (f a).1 = a.1} where
  toFun f := ⟨fun a => ⟨a.1, f a.1 a.2⟩, fun _ => rfl⟩
  invFun f x a := cast (congrArg B (f.2 ⟨x,a⟩)) (f.1 ⟨x,a⟩).2
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext a
    rcases a with ⟨x,a⟩
    apply Sigma.ext (f.2 ⟨x,a⟩).symm
    exact cast_heq _ _

/-- Dependent exponential along a display, against any displayed family.
A constant family includes the product-projection case. -/
def curry (C : Sigma A → Type u) :
    (∀ z : Sigma A, B z.1 → C z) ≃ (∀ x, B x → ∀ a : A x, C ⟨x,a⟩) where
  toFun f x b a := f ⟨x,a⟩ b
  invFun f z b := f z.1 b z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem curry_natural (C : Sigma A → Type u) (D : Γ → Type u)
    (h : ∀ x, D x → B x) (f : ∀ z : Sigma A, B z.1 → C z) :
    curry A D C (fun z d => f z (h z.1 d)) =
      fun x d => curry A B C f x (h x d) := rfl

/-- A map to the pullback of a display is a map to the original total
space with the prescribed base component. -/
def pullback {Θ : Type u} (σ : Δ → Γ) (p : Θ → Δ) :
    (∀ t, A (σ (p t))) ≃ {g : Θ → Sigma A // ∀ t, (g t).1 = σ (p t)} where
  toFun f := ⟨fun t => ⟨σ (p t), f t⟩, fun _ => rfl⟩
  invFun g t := cast (congrArg A (g.2 t)) (g.1 t).2
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    funext t
    apply Sigma.ext (g.2 t).symm
    exact cast_heq _ _

def productCone (X Y Z : Type u) : (Z → X × Y) ≃ (Z → X) × (Z → Y) where
  toFun f := (Prod.fst ∘ f, Prod.snd ∘ f)
  invFun p z := (p.1 z, p.2 z)
  left_inv _ := rfl
  right_inv _ := rfl

end Families

section Sums
variable {U V Γ Δ : Type u} (A : U → Type u) (B : V → Type u)

/-- A name for the first family, and a name for the second for each
possible first component. The space of names is independent of Γ. -/
abbrev Name := Σ i : U, A i → V

abbrev Data (n : Name A (V := V)) := Σ a : A n.1, B (n.2 a)

variable {A B}

def name (i : Γ → U) (j : (x : Γ) → A (i x) → V) (x : Γ) : Name A (V := V) := ⟨i x, j x⟩

theorem name_change (i : Γ → U) (j : (x : Γ) → A (i x) → V) (σ : Δ → Γ) :
    name (A := A) i j ∘ σ = name (A := A) (i ∘ σ) (fun y => j (σ y)) := rfl

/-- The chosen pairing can permute the representation. Its dependent
eliminator has to transport the result back along the inverse law. -/
def split {X : Type u} (e : Equiv.Perm X) (P : X → Type u)
    (d : ∀ x, P (e x)) (y : X) : P y :=
  cast (congrArg P (e.apply_symm_apply y)) (d (e.symm y))

theorem beta {X : Type u} (e : Equiv.Perm X) (P : X → Type u)
    (d : ∀ x, P (e x)) (x : X) : split e P d (e x) = d x := by
  unfold split
  exact eq_of_heq ((cast_heq _ _).trans (by rw [e.symm_apply_apply]))

/-- Transport an arbitrary dependent method between layouts. -/
theorem split_compare {X : Type u} (e f : Equiv.Perm X) (P : X → Type u)
    (d : ∀ z, P (f z)) (y : X) :
    split e (fun x => P (f (e.symm x)))
        (fun z => cast (congrArg (fun t => P (f t)) (e.symm_apply_apply z).symm) (d z)) y =
      split f P d (f (e.symm y)) := by
  rw [beta]
  unfold split
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

variable (n : Γ → Name A (V := V))
    (layout : ∀ x, Equiv.Perm (Data A B (n x)))
    (generic : ∀ c : Name A (V := V), Equiv.Perm (Data A B c))

def compareAt (x : Γ) : Equiv.Perm (Data A B (n x)) :=
  (layout x).symm.trans (generic (n x))

theorem pair_compare (x : Γ) (z : Data A B (n x)) :
    compareAt n layout generic x (layout x z) = generic (n x) z :=
  congrArg (generic (n x)) ((layout x).symm_apply_apply z)

/-- Recomputing the native layout after substitution needs a comparison
at every stage. These comparisons compose, including on encoded values. -/
theorem paste {X : Type u} (e f g : Equiv.Perm X) :
    (e.symm.trans f).trans (f.symm.trans g) = e.symm.trans g := by
  ext x
  simp

def pull {C : Γ → Type*} (σ : Δ → Γ) (d : ∀ x, C x) : ∀ y, C (σ y) :=
  fun y => d (σ y)

def introAt (z : ∀ x, Data A B (n x)) (x : Γ) := generic (n x) (z x)

def splitAt (P : ∀ x, Data A B (n x) → Type u)
    (d : ∀ x z, P x (generic (n x) z)) (x : Γ) := split (generic (n x)) (P x) (d x)

theorem strict_pair (σ : Δ → Γ) (z : ∀ x, Data A B (n x)) :
    pull σ (introAt n generic z) = introAt (n ∘ σ) generic (pull σ z) := rfl

theorem strict_split (σ : Δ → Γ) (P : ∀ x, Data A B (n x) → Type u)
    (d : ∀ x z, P x (generic (n x) z)) :
    pull σ (splitAt n generic P d) =
      splitAt (n ∘ σ) generic (pull σ P) (pull σ d) := rfl

end Sums

/- A table with a short header branch and a variable-length payload.
A native encoder reverses lane numbers when batching an even number
of rows. The local universe uses one layout for each packet shape. -/
abbrev Tag (_ : Unit) := Bool
abbrev Lane (m : ℕ) := Fin (m+1)
abbrev Shape := Name Tag (V := ℕ)
def shape (m : ℕ) : Shape := ⟨(), fun b => if b then m else 0⟩

def reverse (c : Shape) : Equiv.Perm (Data Tag Lane c) :=
  Equiv.sigmaCongrRight fun _ => Fin.revPerm

def native {Γ : Type} [Fintype Γ] (n : Γ → Shape) (x : Γ) :
    Equiv.Perm (Data Tag Lane (n x)) :=
  if Fintype.card Γ % 2 = 0 then reverse (n x) else Equiv.refl _

def fixed (c : Shape) : Equiv.Perm (Data Tag Lane c) := Equiv.refl _

def batch (i : Fin 4) := shape (i.val + 2)
def select (i : Fin 3) : Fin 4 := i.succ
def drop (i : Fin 2) : Fin 3 := i.succ

def first (m : ℕ) : Data Tag Lane (shape m) := ⟨true, ⟨0, Nat.succ_pos _⟩⟩

example :
    let z := first 4
    (native batch (select (drop 0)) z).2.val = 4 ∧
    (native (batch ∘ select) (drop 0) z).2.val = 0 ∧
    (native (batch ∘ select ∘ drop) 0 z).2.val = 4 := by decide +kernel

/-- Forgetting the encoder loses the selected pair on the same carrier. -/
theorem forgets_choice :
    native batch 2 (first 4) ≠ fixed (batch 2) (first 4) := by
  intro he
  have h := congrArg (fun z : Data Tag Lane (batch 2) => z.2.val) he
  exact (by decide : (4 : ℕ) ≠ 0) h

example : compareAt batch (native batch) fixed 2 (native batch 2 (first 4)) = first 4 :=
  pair_compare batch (native batch) fixed 2 (first 4)

end Packet

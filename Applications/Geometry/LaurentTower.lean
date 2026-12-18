import Applications.Geometry.BandCategory
import Applications.Matroid.LaurentBand
import Applications.Matroid.UniversalUnits

/-! # Successive Laurent extensions of a band -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.LaurentBand
universe u v w

/-- Each successor adjoins one independent unit, with coefficientwise nullity. -/
def tower (A : BandCat.{u}) : ℕ → BandCat.{u}
  | 0 => A
  | n + 1 => .of (Carrier (tower A n))

variable (A : BandCat.{u}) {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {C : Type w} [CommMonoidWithZero C] [NullRelation C] [Band C]

private def prepend {X Y : Type*} (n : ℕ) :
    (X × (Fin n → Y)) × Y ≃ X × (Fin (n + 1) → Y) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ ↦ Y))))

/-- The newest variable comes first. -/
def towerEquiv : (n : ℕ) → Hom (tower A n) B ≃ Hom A B × (Fin n → Bˣ)
  | 0 => {
      toFun f := (f,Fin.elim0)
      invFun p := p.1
      left_inv _ := rfl
      right_inv _ := Prod.ext rfl (Subsingleton.elim _ _) }
  | n + 1 => (homEquiv (A := tower A n)).trans
      ((Equiv.prodCongr (towerEquiv n) (Equiv.refl _)).trans (prepend n))

theorem towerEquiv_natural (n : ℕ) (f : Hom (tower A n) B) (g : Hom B C) :
    towerEquiv A n (g.comp f) =
      (g.comp (towerEquiv A n f).1,g.onUnits ∘ (towerEquiv A n f).2) := by
  induction n with
  | zero => exact Prod.ext rfl (Subsingleton.elim _ _)
  | succ n ih =>
    change Hom (Carrier (tower A n)) B at f
    change prepend n (towerEquiv A n (g.comp (homEquiv f).1),g.onUnits (homEquiv f).2) = _
    rw [ih]
    apply Prod.ext
    · rfl
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl

variable {I : Type*} {n : ℕ}

/-- Name the variables by the labels of an arbitrary enumeration. -/
def namedEquiv (e : Fin n ≃ I) : Hom (tower A n) B ≃ Hom A B × (I → Bˣ) :=
  (towerEquiv A n).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl _)))

theorem namedEquiv_natural (e : Fin n ≃ I) (f : Hom (tower A n) B) (g : Hom B C) :
    namedEquiv A e (g.comp f) =
      (g.comp (namedEquiv A e f).1,g.onUnits ∘ (namedEquiv A e f).2) := by
  unfold namedEquiv
  rw [Equiv.trans_apply,towerEquiv_natural]
  rfl

end Applications.Matroid.Coefficients.LaurentBand

import Mathlib.Algebra.Free

/-! Direct library control. Use the universal properties as equalities
of homomorphisms to discharge the induction over binary trees. -/

namespace Identities

open FreeMagma

abbrev normalize {X : Type} : FreeMagma X →ₙ* FreeSemigroup X := toFreeSemigroup

theorem factor {X A : Type} [Semigroup A] (r : X → A) (p : FreeMagma X) :
    FreeSemigroup.lift r (normalize p) = lift r p :=
  DFunLike.congr_fun (show (FreeSemigroup.lift r).comp normalize =
    lift r from FreeMagma.hom_ext rfl) p

def Valid {X : Type} (p q : FreeMagma X) : Prop :=
  ∀ (A : Type) [Semigroup A] (r : X → A), lift r p = lift r q

theorem criterion {X : Type} (p q : FreeMagma X) :
    Valid p q ↔ normalize p = normalize q := by
  constructor
  · exact fun h => h (FreeSemigroup X) FreeSemigroup.of
  · intro h A _ r
    rw [← factor r p, ← factor r q, h]

def solve {X : Type} [DecidableEq X] (p q : FreeMagma X) : Decidable (Valid p q) :=
  decidable_of_iff' _ (criterion p q)

theorem subst {X Y : Type} (σ : X → FreeMagma Y) (p : FreeMagma X) :
    normalize (lift σ p) = FreeSemigroup.lift (normalize ∘ σ) (normalize p) := by
  rw [factor]
  exact DFunLike.congr_fun (show normalize.comp (lift σ) =
    lift (normalize ∘ σ) from FreeMagma.hom_ext rfl) p

theorem substitute {X Y : Type} (σ : X → FreeMagma Y) {p q : FreeMagma X}
    (h : Valid p q) : Valid (lift σ p) (lift σ q) := by
  rw [criterion, subst, subst, (criterion p q).mp h]

def localAt {X : Type} (p : FreeMagma X) (body : FreeMagma (Option X)) :=
  lift (fun | none => p | some x => of x) body

def sample (capture : Bool) : FreeMagma Bool :=
  localAt (of false * of true)
    (localAt (of none * of (some false)) (of none * of (if capture then none else some none)))

example : Valid (sample false) ((of false * of true * of false) * (of false * of true)) :=
  (criterion _ _).mpr rfl

example : ¬Valid (sample false) (sample true) := by rw [criterion]; decide

end Identities

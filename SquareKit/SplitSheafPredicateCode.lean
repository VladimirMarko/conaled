import SquareKit.SheafPredicateCode
import SquareKit.SplitSheafTruncation
/-! Predicate codes classify local inhabitation of dependent families.
Decoding a collected family gives its propositional truncation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type (max u v))}
abbrev predicateCodes (A : Ty Γ) : Ty Γ := SheafPredicateCode.predicateFamily A

def holdsType (A : Ty Γ) (c : Tm (predicateCodes A)) : Ty (extension A) :=
  proofType (SheafPredicateCode.holds A c) (SheafPredicateCode.holds_closed A c)

def collectType (A : Ty Γ) (B : Ty (extension A)) : Tm (predicateCodes A) :=
  SheafPredicateCode.collect A (SheafTruncation.predicate (p B)) (SheafImage.localImage_isSheaf _ _)

theorem holdsType_collect (A : Ty Γ) (B : Ty (extension A)) :
    holdsType A (collectType A B) = trunc B := by
  apply Ty.ext
  exact congrArg proofFamily (SheafPredicateCode.holds_collect A _ _)

theorem holdsType_proposition (A : Ty Γ) (c : Tm (predicateCodes A)) :
    IsProposition (holdsType A c) := by
  intro x
  change Subsingleton (ULift (PLift _))
  infer_instance

theorem holdsType_sub (A : Ty Γ) (c : Tm (predicateCodes A)) (σ : Δ ⟶ Γ) :
    tySub (holdsType A c) (lift A σ) =
      holdsType (tySub A σ) (SheafPredicateCode.substitute A c σ) := by
  apply Ty.ext
  exact congrArg proofFamily (SheafPredicateCode.holds_substitution A c σ).symm

theorem collectType_sub (A : Ty Γ) (B : Ty (extension A)) (σ : Δ ⟶ Γ) :
    SheafPredicateCode.substitute A (collectType A B) σ =
      collectType (tySub A σ) (tySub B (lift A σ)) := by
  unfold collectType
  rw [SheafPredicateCode.collect_substitution]
  have h := SheafTruncation.predicate_pullback (extension_pullback B (lift A σ))
  congr 1
/-- A collected proposition is recovered by allowed truncation elimination. -/
def collectPropositionIso (A : Ty Γ) (B : Ty (extension A)) (hB : IsProposition B) :
    extension (holdsType A (collectType A B)) ≅ extension B :=
  eqToIso (congrArg extension (holdsType_collect A B)) ≪≫ propositionTruncIso B hB

private theorem extension_eq_projection {A B : Ty Γ} (h : A = B) :
    eqToHom (congrArg extension h) ≫ p B = p A := by cases h; rfl

theorem collectPropositionIso_projection (A : Ty Γ) (B : Ty (extension A)) (hB : IsProposition B) :
    (collectPropositionIso A B hB).hom ≫ p B = p (holdsType A (collectType A B)) := by
  change (eqToIso (congrArg extension (holdsType_collect A B))).hom ≫
    (propositionTruncIso B hB).hom ≫ p B = _
  rw [propositionTruncIso_projection]
  exact extension_eq_projection (holdsType_collect A B)
end SquareKit.SplitSheaf

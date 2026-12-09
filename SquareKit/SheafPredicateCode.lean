import SquareKit.SheafPredicate
import SquareKit.SplitSheafPi
import SquareKit.SplitSheafConstant
import Mathlib.CategoryTheory.Topos.Sheaf

/-! Predicate codes use the actual sheaf classifier at its declared universe.
The classifier is not resized into a smaller category of sheaves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafPredicateCode
open CategoryTheory Opposite SheafPredicate SplitSheaf
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
abbrev Sh (J : GrothendieckTopology C) := Sheaf J (Type (max u v))
variable {Γ Δ : Sh J}

abbrev codes (J : GrothendieckTopology C) : Sh J := (Sheaf.classifier J).Ω

def truth (J : GrothendieckTopology C) : Subfunctor (codes J).obj :=
  SheafImage.localImage ⊤ (Sheaf.classifier J).truth

theorem truth_closed : Closed (truth J) := SheafImage.localImage_isSheaf _ _

def decode (c : Γ ⟶ codes J) : Subfunctor Γ.obj := (truth J).preimage c.hom

theorem decode_closed (c : Γ ⟶ codes J) : Closed (decode c) :=
  SheafImage.preimage_isSheaf _ _ truth_closed

def classify (P : Subfunctor Γ.obj) (hP : Closed P) : Γ ⟶ codes J :=
  (Sheaf.classifier J).χ (inclusion P hP)

theorem decode_classify (P : Subfunctor Γ.obj) (hP : Closed P) :
    decode (classify P hP) = P := by
  have h := SheafImage.beck_chevalley ⊤
    ((Sheaf.classifier J).isPullback (inclusion P hP)).flip
  exact h.trans (subtype_image P hP)

theorem classify_preimage (P : Subfunctor Γ.obj) (hP : Closed P) (σ : Δ ⟶ Γ) :
    σ ≫ classify P hP = classify (P.preimage σ.hom) (SheafImage.preimage_isSheaf P σ hP) :=
  (Sheaf.classifier J).uniq _ (((subtype_pullback P hP σ).paste_horiz
    ((Sheaf.classifier J).isPullback (inclusion P hP)).flip).flip)

theorem decode_comp (c : Γ ⟶ codes J) (σ : Δ ⟶ Γ) :
    decode (σ ≫ c) = (decode c).preimage σ.hom := rfl

/-- Codes for predicates on a dependent domain are dependent functions into Ω. -/
def predicateFamily (A : Ty Γ) : Ty Γ :=
  SplitSheafPi.pi A (constant (codes J) (extension A))

def collect (A : Ty Γ) (P : Subfunctor (extension A).obj) (hP : Closed P) :
    Tm (predicateFamily A) :=
  SplitSheafPi.lam A (constantTerm (codes J) (classify P hP))

def evaluation (A : Ty Γ) (c : Tm (predicateFamily A)) : extension A ⟶ codes J :=
  pair (constant (codes J) (extension A)) (𝟙 _) (SplitSheafPi.unlam A c) ≫
    constantValue (codes J)

def holds (A : Ty Γ) (c : Tm (predicateFamily A)) : Subfunctor (extension A).obj :=
  decode (evaluation A c)

theorem holds_closed (A : Ty Γ) (c : Tm (predicateFamily A)) : Closed (holds A c) :=
  decode_closed _

theorem evaluation_collect (A : Ty Γ) (P : Subfunctor (extension A).obj) (hP : Closed P) :
    evaluation A (collect A P hP) = classify P hP := by
  unfold evaluation collect
  rw [SplitSheafPi.beta]
  rfl

theorem holds_collect (A : Ty Γ) (P : Subfunctor (extension A).obj) (hP : Closed P) :
    holds A (collect A P hP) = P := by
  rw [holds, evaluation_collect, decode_classify]

theorem predicateFamily_substitution (A : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (predicateFamily A) σ = predicateFamily (tySub A σ) :=
  SplitSheafPi.substitution A _ σ

def substitute (A : Ty Γ) (c : Tm (predicateFamily A)) (σ : Δ ⟶ Γ) :
    Tm (predicateFamily (tySub A σ)) :=
  transport (predicateFamily_substitution A σ) (tmSub c σ)

theorem evaluation_substitution (A : Ty Γ) (c : Tm (predicateFamily A)) (σ : Δ ⟶ Γ) :
    evaluation (tySub A σ) (substitute A c σ) = SplitSheaf.lift A σ ≫ evaluation A c := by
  unfold evaluation substitute
  rw [SplitSheafPi.unlam_substitution]
  rfl

theorem holds_substitution (A : Ty Γ) (c : Tm (predicateFamily A)) (σ : Δ ⟶ Γ) :
    holds (tySub A σ) (substitute A c σ) = (holds A c).preimage (SplitSheaf.lift A σ).hom := by
  rw [holds, evaluation_substitution, decode_comp]
  rfl

theorem collect_substitution (A : Ty Γ) (P : Subfunctor (extension A).obj)
    (hP : Closed P) (σ : Δ ⟶ Γ) :
    substitute A (collect A P hP) σ =
      collect (tySub A σ) (P.preimage (SplitSheaf.lift A σ).hom)
        (SheafImage.preimage_isSheaf P (SplitSheaf.lift A σ) hP) := by
  unfold substitute collect
  rw [SplitSheafPi.lam_substitution, ← classify_preimage]
  rfl

end SquareKit.SheafPredicateCode

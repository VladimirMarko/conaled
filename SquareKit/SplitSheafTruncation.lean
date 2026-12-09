import SquareKit.SplitSheafProposition
import SquareKit.SheafTruncation
/-! Local propositional truncation for split families. Elimination accepts
only proposition targets and commutes with changes of context. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type w)}
def IsProposition (A : Ty Γ) : Prop := ∀ x, Subsingleton (A.family.obj x)
theorem proofType_proposition (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    IsProposition (proofType P hP) := by
  intro x
  change Subsingleton (ULift (PLift _))
  infer_instance

theorem proposition_projection (A : Ty Γ) (hA : IsProposition A) :
    ∀ U, Function.Injective ((p A).hom.app U) := by
  intro U x y h
  rcases x with ⟨γ, a⟩
  rcases y with ⟨δ, b⟩
  change γ = δ at h
  subst δ
  have : a = b := (hA (Γ.obj.elementsMk U γ)).elim a b
  cases this
  rfl

def trunc (A : Ty Γ) : Ty Γ :=
  proofType (SheafTruncation.predicate (p A)) (SheafImage.localImage_isSheaf _ _)
theorem trunc_proposition (A : Ty Γ) : IsProposition (trunc A) := by
  intro x
  change Subsingleton (ULift (PLift _))
  infer_instance

def truncIso (A : Ty Γ) : extension (trunc A) ≅ SheafTruncation.object (p A) where
  hom := ⟨(proofTotalIso (SheafTruncation.predicate (p A))).hom⟩
  inv := ⟨(proofTotalIso (SheafTruncation.predicate (p A))).inv⟩

def truncIntro (A : Ty Γ) : extension A ⟶ extension (trunc A) :=
  SheafTruncation.intro (p A) ≫ (truncIso A).inv

theorem truncIntro_projection (A : Ty Γ) : truncIntro A ≫ p (trunc A) = p A := rfl

def truncRecMap (A B : Ty Γ) (hB : IsProposition B) (t : Tm (tySub B (p A))) :
    extension (trunc A) ⟶ extension B :=
  (truncIso A).hom ≫ SheafTruncation.rec (p A) (p B) (proposition_projection B hB)
    (pair B (p A) t) rfl

theorem truncRecMap_projection (A B : Ty Γ) (hB : IsProposition B) (t : Tm (tySub B (p A))) :
    truncRecMap A B hB t ≫ p B = p (trunc A) := by
  exact (Category.assoc _ _ _).trans (congrArg ((truncIso A).hom ≫ ·)
    (SheafTruncation.rec_projection (p A) (p B) (proposition_projection B hB) (pair B (p A) t) rfl))

def truncRec (A B : Ty Γ) (hB : IsProposition B) (t : Tm (tySub B (p A))) :
    Tm (tySub B (p (trunc A))) := readTerm B (truncRecMap A B hB t) (truncRecMap_projection A B hB t)

theorem truncRecMap_beta (A B : Ty Γ) (hB : IsProposition B) (t : Tm (tySub B (p A))) :
    truncIntro A ≫ truncRecMap A B hB t = pair B (p A) t := by
  simp only [truncIntro, truncRecMap, ← Category.assoc]
  exact SheafTruncation.rec_beta _ _ _ _ _

theorem truncRec_beta (A B : Ty Γ) (hB : IsProposition B) (t : Tm (tySub B (p A))) :
    HEq (tmSub (truncRec A B hB t) (truncIntro A)) t := by
  have h := truncRecMap_beta A B hB t
  rw [← pair_read B (truncRecMap A B hB t) (truncRecMap_projection A B hB t)] at h
  rw [← pair_natural] at h
  have hh (f g : extension A ⟶ extension B) (he : f = g) :
      HEq (tmSub (q B) f) (tmSub (q B) g) := by cases he; rfl
  exact hh _ _ h
theorem trunc_sub (A : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (trunc A) σ = trunc (tySub A σ) := by
  apply Ty.ext
  exact congrArg proofFamily (SheafTruncation.predicate_pullback (extension_pullback A σ))

theorem proposition_sub (A : Ty Γ) (hA : IsProposition A) (σ : Δ ⟶ Γ) :
    IsProposition (tySub A σ) := fun x => hA (σ.hom.mapElements.obj x)

theorem proposition_terms (A : Ty Γ) (hA : IsProposition A) : Subsingleton (Tm A) := by
  constructor
  intro t s
  apply SplitPresheaf.Tm.ext
  funext x
  exact (hA x).elim _ _
def truncMap (A : Ty Γ) (σ : Δ ⟶ Γ) :
    extension (trunc (tySub A σ)) ⟶ extension (trunc A) :=
  (truncIso (tySub A σ)).hom ≫
    SheafTruncation.comparison (extension_pullback A σ) ≫ (truncIso A).inv

theorem truncMap_projection (A : Ty Γ) (σ : Δ ⟶ Γ) :
    truncMap A σ ≫ p (trunc A) = p (trunc (tySub A σ)) ≫ σ := rfl

theorem truncIntro_natural (A : Ty Γ) (σ : Δ ⟶ Γ) :
    truncIntro (tySub A σ) ≫ truncMap A σ = lift A σ ≫ truncIntro A := by
  ext U x
  apply proposition_projection (trunc A) (trunc_proposition A) U
  rfl

theorem truncRecMap_natural (A B : Ty Γ) (hB : IsProposition B)
    (t : Tm (tySub B (p A))) (σ : Δ ⟶ Γ)
    (t' : Tm (tySub (tySub B σ) (p (tySub A σ)))) :
    truncRecMap (tySub A σ) (tySub B σ) (proposition_sub B hB σ) t' ≫ lift B σ =
      truncMap A σ ≫ truncRecMap A B hB t := by
  ext U x
  apply proposition_projection B hB U
  have h : (truncRecMap (tySub A σ) (tySub B σ) (proposition_sub B hB σ) t' ≫ lift B σ) ≫ p B =
      (truncMap A σ ≫ truncRecMap A B hB t) ≫ p B := by
    rw [Category.assoc, lift_p, ← Category.assoc, truncRecMap_projection,
      Category.assoc, truncRecMap_projection, truncMap_projection]
  exact congrArg (fun k => k.hom.app U x) h
/-- Recovering a truncated proposition uses its restricted eliminator. -/
def propositionTruncIso (A : Ty Γ) (hA : IsProposition A) :
    extension (trunc A) ≅ extension A where
  hom := truncRecMap A A hA (q A)
  inv := truncIntro A
  hom_inv_id := by
    ext U x
    apply proposition_projection (trunc A) (trunc_proposition A) U
    have h : (truncRecMap A A hA (q A) ≫ truncIntro A) ≫ p (trunc A) = p (trunc A) := by
      rw [Category.assoc, truncIntro_projection, truncRecMap_projection]
    exact congrArg (fun k => k.hom.app U x) h
  inv_hom_id := truncRecMap_beta A A hA (q A)

theorem propositionTruncIso_projection (A : Ty Γ) (hA : IsProposition A) :
    (propositionTruncIso A hA).hom ≫ p A = p (trunc A) := truncRecMap_projection A A hA (q A)
end SquareKit.SplitSheaf

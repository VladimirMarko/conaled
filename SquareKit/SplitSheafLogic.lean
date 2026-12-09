import SquareKit.SplitSheafTruncation

/-! Local disjunction and falsehood for split sheaf families. Elimination
retains a proposition target; empty-covered stages use closed bottom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ Ξ : Sheaf J (Type w)}
def localOr (A B : Ty Γ) : Ty Γ :=
  proofType (SheafPredicate.join (SheafTruncation.predicate (p A)) (SheafTruncation.predicate (p B)))
    (SheafPredicate.join_closed _ _)
theorem localOr_proposition (A B : Ty Γ) : IsProposition (localOr A B) := proofType_proposition _ _
def localOrLeft (A B : Ty Γ) : extension A ⟶ extension (localOr A B) :=
  pair (localOr A B) (p A) (prove ((SheafPredicate.join (SheafTruncation.predicate (p A)) (SheafTruncation.predicate (p B))).preimage (p A).hom)
    (SheafImage.preimage_isSheaf _ _ (SheafPredicate.join_closed _ _)) (fun U x =>
    ((SheafTruncation.predicate (p A)) ⊔ (SheafTruncation.predicate (p B))).le_sheafify J U
      (Or.inl (((SheafTruncation.intro (p A)).hom.app U x).property))))
def localOrRight (A B : Ty Γ) : extension B ⟶ extension (localOr A B) :=
  pair (localOr A B) (p B) (prove ((SheafPredicate.join (SheafTruncation.predicate (p A)) (SheafTruncation.predicate (p B))).preimage (p B).hom)
    (SheafImage.preimage_isSheaf _ _ (SheafPredicate.join_closed _ _)) (fun U x =>
    ((SheafTruncation.predicate (p A)) ⊔ (SheafTruncation.predicate (p B))).le_sheafify J U
      (Or.inr (((SheafTruncation.intro (p B)).hom.app U x).property))))

def proofEliminateMap (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (D : Ty Γ) (hD : IsProposition D) (h : P ≤ Subfunctor.range (p D).hom) :
    extension (proofType P hP) ⟶ extension D :=
  SheafPredicate.lift _ (SheafTruncation.range_closed (p D) (proposition_projection D hD))
    (p (proofType P hP)) (fun U x => h U x.2.down.down) ≫
      (SheafTruncation.rangeIso (p D) (proposition_projection D hD)).inv

theorem proofEliminateMap_projection (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (D : Ty Γ) (hD : IsProposition D) (h : P ≤ Subfunctor.range (p D).hom) :
    proofEliminateMap P hP D hD h ≫ p D = p (proofType P hP) := by
  have hi := congrArg (fun k => (SheafTruncation.rangeIso (p D) (proposition_projection D hD)).inv ≫ k)
    (SheafTruncation.rangeIso_projection (p D) (proposition_projection D hD))
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp] at hi
  unfold proofEliminateMap
  rw [Category.assoc,← hi]
  rfl

theorem branch_range (A D : Ty Γ) (hD : IsProposition D) (t : Tm (tySub D (p A))) :
    SheafTruncation.predicate (p A) ≤ Subfunctor.range (p D).hom := by
  apply (SheafImage.adjunction ⊤ (p A) _ (SheafTruncation.range_closed (p D) (proposition_projection D hD))).mpr
  intro U x _
  exact ⟨(pair D (p A) t).hom.app U x,rfl⟩

def localOrEliminateMap (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    extension (localOr A B) ⟶ extension D :=
  proofEliminateMap _ _ D hD ((SheafPredicate.join_le _ _ _
    (SheafTruncation.range_closed (p D) (proposition_projection D hD))).mpr
      ⟨branch_range A D hD a,branch_range B D hD b⟩)
theorem localOrEliminateMap_projection (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    localOrEliminateMap A B D hD a b ≫ p D = p (localOr A B) :=
  proofEliminateMap_projection _ _ _ _ _

def localOrEliminate (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    Tm (tySub D (p (localOr A B))) :=
  readTerm D (localOrEliminateMap A B D hD a b) (localOrEliminateMap_projection A B D hD a b)

theorem localOr_sub (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (localOr A B) σ = localOr (tySub A σ) (tySub B σ) := by
  apply Ty.ext
  have h := (SheafPredicate.join_preimage (SheafTruncation.predicate (p A)) (SheafTruncation.predicate (p B)) σ).trans
    (congrArg₂ SheafPredicate.join (SheafTruncation.predicate_pullback (extension_pullback A σ))
      (SheafTruncation.predicate_pullback (extension_pullback B σ)))
  exact congrArg (fun P : Subfunctor Δ.obj => proofFamily P) h

theorem localOrLeft_projection (A B : Ty Γ) : localOrLeft A B ≫ p (localOr A B) = p A := rfl
theorem localOrRight_projection (A B : Ty Γ) : localOrRight A B ≫ p (localOr A B) = p B := rfl

theorem localOrEliminateMap_left (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    localOrLeft A B ≫ localOrEliminateMap A B D hD a b = pair D (p A) a := by
  ext U x
  apply proposition_projection D hD U
  have h : (localOrLeft A B ≫ localOrEliminateMap A B D hD a b) ≫ p D = (pair D (p A) a) ≫ p D := by
    rw [Category.assoc,localOrEliminateMap_projection]
    rfl
  exact congrArg (fun k => k.hom.app U x) h

theorem localOrEliminateMap_right (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    localOrRight A B ≫ localOrEliminateMap A B D hD a b = pair D (p B) b := by
  ext U x
  apply proposition_projection D hD U
  have h : (localOrRight A B ≫ localOrEliminateMap A B D hD a b) ≫ p D = (pair D (p B) b) ≫ p D := by
    rw [Category.assoc,localOrEliminateMap_projection]
    rfl
  exact congrArg (fun k => k.hom.app U x) h

theorem localOrEliminate_left (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    HEq (tmSub (localOrEliminate A B D hD a b) (localOrLeft A B)) a := by
  have h := localOrEliminateMap_left A B D hD a b
  rw [← pair_read D (localOrEliminateMap A B D hD a b) (localOrEliminateMap_projection A B D hD a b)] at h
  rw [← pair_natural] at h
  have hh (f g : extension A ⟶ extension D) (he : f = g) : HEq (tmSub (q D) f) (tmSub (q D) g) := by cases he; rfl
  exact hh _ _ h

theorem localOrEliminate_right (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) :
    HEq (tmSub (localOrEliminate A B D hD a b) (localOrRight A B)) b := by
  have h := localOrEliminateMap_right A B D hD a b
  rw [← pair_read D (localOrEliminateMap A B D hD a b) (localOrEliminateMap_projection A B D hD a b)] at h
  rw [← pair_natural] at h
  have hh (f g : extension B ⟶ extension D) (he : f = g) : HEq (tmSub (q D) f) (tmSub (q D) g) := by cases he; rfl
  exact hh _ _ h

def falseType (Γ : Sheaf J (Type w)) : Ty Γ := proofType (SheafPredicate.bottom Γ) (SheafPredicate.bottom_closed)
theorem falseType_proposition : IsProposition (falseType Γ) := proofType_proposition _ _
def falseEliminateMap (D : Ty Γ) (hD : IsProposition D) : extension (falseType Γ) ⟶ extension D :=
  proofEliminateMap _ _ D hD (SheafPredicate.bottom_le _ (SheafTruncation.range_closed (p D) (proposition_projection D hD)))
theorem falseEliminateMap_projection (D : Ty Γ) (hD : IsProposition D) :
    falseEliminateMap D hD ≫ p D = p (falseType Γ) := proofEliminateMap_projection _ _ _ _ _
def falseEliminate (D : Ty Γ) (hD : IsProposition D) : Tm (tySub D (p (falseType Γ))) :=
  readTerm D (falseEliminateMap D hD) (falseEliminateMap_projection D hD)
theorem falseType_sub (σ : Δ ⟶ Γ) : tySub (falseType Γ) σ = falseType Δ := by
  apply Ty.ext
  exact congrArg (fun P : Subfunctor Δ.obj => proofFamily P) (SheafPredicate.bottom_preimage σ)

private theorem proofExtension_eq_projection {A B : Ty Γ} (h : A = B) :
    eqToHom (congrArg extension h) ≫ p B = p A := by cases h; rfl

def localOrMap (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    extension (localOr (tySub A σ) (tySub B σ)) ⟶ extension (localOr A B) :=
  eqToHom (congrArg extension (localOr_sub A B σ).symm) ≫ lift (localOr A B) σ

theorem localOrMap_projection (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    localOrMap A B σ ≫ p (localOr A B) = p (localOr (tySub A σ) (tySub B σ)) ≫ σ := by
  unfold localOrMap
  rw [Category.assoc,lift_p,← Category.assoc,proofExtension_eq_projection (localOr_sub A B σ).symm]

theorem localOrLeft_natural (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    localOrLeft (tySub A σ) (tySub B σ) ≫ localOrMap A B σ = lift A σ ≫ localOrLeft A B := by
  ext U x
  apply proposition_projection (localOr A B) (localOr_proposition A B) U
  have h : (localOrLeft (tySub A σ) (tySub B σ) ≫ localOrMap A B σ) ≫ p (localOr A B) =
      (lift A σ ≫ localOrLeft A B) ≫ p (localOr A B) := by
    rw [Category.assoc,localOrMap_projection,← Category.assoc,localOrLeft_projection,
      Category.assoc,localOrLeft_projection,lift_p]
  exact congrArg (fun k => k.hom.app U x) h

theorem localOrRight_natural (A B : Ty Γ) (σ : Δ ⟶ Γ) :
    localOrRight (tySub A σ) (tySub B σ) ≫ localOrMap A B σ = lift B σ ≫ localOrRight A B := by
  ext U x
  apply proposition_projection (localOr A B) (localOr_proposition A B) U
  have h : (localOrRight (tySub A σ) (tySub B σ) ≫ localOrMap A B σ) ≫ p (localOr A B) =
      (lift B σ ≫ localOrRight A B) ≫ p (localOr A B) := by
    rw [Category.assoc,localOrMap_projection,← Category.assoc,localOrRight_projection,
      Category.assoc,localOrRight_projection,lift_p]
  exact congrArg (fun k => k.hom.app U x) h

theorem localOrEliminateMap_natural (A B D : Ty Γ) (hD : IsProposition D)
    (a : Tm (tySub D (p A))) (b : Tm (tySub D (p B))) (σ : Δ ⟶ Γ)
    (a' : Tm (tySub (tySub D σ) (p (tySub A σ))))
    (b' : Tm (tySub (tySub D σ) (p (tySub B σ)))) :
    localOrEliminateMap (tySub A σ) (tySub B σ) (tySub D σ) (proposition_sub D hD σ) a' b' ≫ lift D σ =
      localOrMap A B σ ≫ localOrEliminateMap A B D hD a b := by
  ext U x
  apply proposition_projection D hD U
  have h : (localOrEliminateMap (tySub A σ) (tySub B σ) (tySub D σ) (proposition_sub D hD σ) a' b' ≫ lift D σ) ≫ p D =
      (localOrMap A B σ ≫ localOrEliminateMap A B D hD a b) ≫ p D := by
    rw [Category.assoc,lift_p,← Category.assoc,localOrEliminateMap_projection,
      Category.assoc,localOrEliminateMap_projection,localOrMap_projection]
  exact congrArg (fun k => k.hom.app U x) h

def localOrFalseIso (A : Ty Γ) (hA : IsProposition A) : extension (localOr A (falseType Γ)) ≅ extension A where
  hom := localOrEliminateMap A (falseType Γ) A hA (q A) (falseEliminate A hA)
  inv := localOrLeft A (falseType Γ)
  hom_inv_id := by
    ext U x
    apply proposition_projection (localOr A (falseType Γ)) (localOr_proposition _ _) U
    have h : (localOrEliminateMap A (falseType Γ) A hA (q A) (falseEliminate A hA) ≫ localOrLeft A (falseType Γ)) ≫
        p (localOr A (falseType Γ)) = p (localOr A (falseType Γ)) := by
      rw [Category.assoc,localOrLeft_projection,localOrEliminateMap_projection]
    exact congrArg (fun k => k.hom.app U x) h
  inv_hom_id := localOrEliminateMap_left A (falseType Γ) A hA (q A) (falseEliminate A hA)
def falseMap (σ : Δ ⟶ Γ) : extension (falseType Δ) ⟶ extension (falseType Γ) :=
  eqToHom (congrArg extension (falseType_sub σ).symm) ≫ lift (falseType Γ) σ

theorem falseMap_projection (σ : Δ ⟶ Γ) :
    falseMap σ ≫ p (falseType Γ) = p (falseType Δ) ≫ σ := by
  unfold falseMap
  rw [Category.assoc,lift_p,← Category.assoc,proofExtension_eq_projection (falseType_sub σ).symm]

theorem falseMap_id : falseMap (𝟙 Γ) = 𝟙 (extension (falseType Γ)) := by
  ext U x
  apply proposition_projection (falseType Γ) falseType_proposition U
  have h : falseMap (𝟙 Γ) ≫ p (falseType Γ) = (𝟙 (extension (falseType Γ))) ≫ p (falseType Γ) := by
    rw [falseMap_projection,Category.comp_id,Category.id_comp]
  exact congrArg (fun k => k.hom.app U x) h

theorem falseMap_comp (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) :
    falseMap τ ≫ falseMap σ = falseMap (τ ≫ σ) := by
  ext U x
  apply proposition_projection (falseType Γ) falseType_proposition U
  have h : (falseMap τ ≫ falseMap σ) ≫ p (falseType Γ) = falseMap (τ ≫ σ) ≫ p (falseType Γ) := by
    rw [Category.assoc,falseMap_projection,← Category.assoc,falseMap_projection,
      Category.assoc,falseMap_projection]
  exact congrArg (fun k => k.hom.app U x) h

theorem falseEliminateMap_natural (D : Ty Γ) (hD : IsProposition D) (σ : Δ ⟶ Γ) :
    falseEliminateMap (tySub D σ) (proposition_sub D hD σ) ≫ lift D σ =
      falseMap σ ≫ falseEliminateMap D hD := by
  ext U x
  apply proposition_projection D hD U
  have h : (falseEliminateMap (tySub D σ) (proposition_sub D hD σ) ≫ lift D σ) ≫ p D =
      (falseMap σ ≫ falseEliminateMap D hD) ≫ p D := by
    rw [Category.assoc,lift_p,← Category.assoc,falseEliminateMap_projection,
      Category.assoc,falseEliminateMap_projection,falseMap_projection]
  exact congrArg (fun k => k.hom.app U x) h
end SquareKit.SplitSheaf

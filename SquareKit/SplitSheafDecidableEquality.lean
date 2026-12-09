import SquareKit.Internal.DependentJudgments.SheafPi
import SquareKit.SplitSheafLogic

/-! Local equality decisions become proposition terms through all-restriction functions.
The decision concerns inhabitants of a fiber, leaving membership unrestricted. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type (max u v))}
theorem proofType_image (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) :
    SheafTruncation.predicate (p (proofType P hP)) = P := by
  have he : (⊤ : Subfunctor (extension (proofType P hP)).obj).image (p (proofType P hP)).hom = P := by
    ext U γ
    constructor
    · rintro ⟨x,_,rfl⟩
      exact x.2.down.down
    · intro h
      exact ⟨⟨γ,⟨⟨h⟩⟩⟩,trivial,rfl⟩
  unfold SheafTruncation.predicate SheafImage.localImage
  rw [he]
  exact (P.eq_sheafify ((isSheaf_iff_isSheaf_of_type _ _).mp Γ.property) hP).symm

def implicationValue (P Q : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (hQ : SheafPredicate.Closed Q) {U : Cᵒᵖ} {γ : Γ.obj.obj U}
    (h : (SheafPredicate.implication P Q).obj U γ) :
    (SplitSheafPi.pi (proofType P hP) (tySub (proofType Q hQ) (p (proofType P hP)))).family.obj
      (Γ.obj.elementsMk U γ) where
  val x := ⟨⟨h x.obj.hom x.val.down.down⟩⟩
  natural _ := rfl

theorem implication_le_function_image (P Q : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (hQ : SheafPredicate.Closed Q) :
    SheafPredicate.implication P Q ≤ SheafTruncation.predicate
      (p (SplitSheafPi.pi (proofType P hP) (tySub (proofType Q hQ) (p (proofType P hP))))) := by
  intro U γ h
  apply Subfunctor.le_sheafify J _ U
  exact ⟨⟨γ,implicationValue P Q hP hQ h⟩,trivial,rfl⟩

theorem identityPredicate_eq_equalizer (A : Ty Γ) (x y : Tm A) :
    identityPredicate A x y = SheafDecidableEquality.equalizer (pair A (𝟙 Γ) x) (pair A (𝟙 Γ) y) := by
  ext U γ
  change (x.val (Γ.obj.elementsMk U γ) = y.val (Γ.obj.elementsMk U γ)) ↔
    ((⟨γ,x.val (Γ.obj.elementsMk U γ)⟩ : ElementFamilies.Total Γ.obj A.family U) =
      ⟨γ,y.val (Γ.obj.elementsMk U γ)⟩)
  simp

theorem identity_decision (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) (x y : Tm A) :
    SheafPredicate.join (identityPredicate A x y)
      (SheafPredicate.implication (identityPredicate A x y) (SheafPredicate.bottom Γ)) = ⊤ := by
  let f := SheafRelation.lift (pair A (𝟙 Γ) x) (pair A (𝟙 Γ) y)
  have he : (SheafDecidableEquality.equality (extension A)).preimage f.hom = identityPredicate A x y :=
    (identityPredicate_eq_equalizer A x y).symm
  have hn : (SheafDecidableEquality.inequality (extension A)).preimage f.hom =
      SheafPredicate.implication (identityPredicate A x y) (SheafPredicate.bottom Γ) := by
    rw [SheafDecidableEquality.inequality,SheafPredicate.implication_preimage,
      SheafPredicate.bottom_preimage,he]
  rw [←hn,←he,←SheafPredicate.join_preimage]
  apply top_unique
  intro U γ _
  exact hA U ⟨γ,x.val (Γ.obj.elementsMk U γ)⟩ ⟨γ,y.val (Γ.obj.elementsMk U γ)⟩ rfl


def equalityDecision (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) (x y : Tm A) :
    Tm (localOr (identityType A x y)
      (SplitSheafPi.pi (identityType A x y) (tySub (falseType Γ) (p (identityType A x y))))) := by
  apply prove
  intro U γ
  have h := identity_decision A hA x y
  have hi := implication_le_function_image (identityPredicate A x y) (SheafPredicate.bottom Γ)
    (identityPredicate_closed A x y) SheafPredicate.bottom_closed
  have hj : SheafPredicate.join (identityPredicate A x y)
      (SheafPredicate.implication (identityPredicate A x y) (SheafPredicate.bottom Γ)) ≤
      SheafPredicate.join (SheafTruncation.predicate (p (identityType A x y)))
        (SheafTruncation.predicate (p (SplitSheafPi.pi (identityType A x y)
          (tySub (falseType Γ) (p (identityType A x y)))))) := by
    apply (SheafPredicate.join_le _ _ _ (SheafPredicate.join_closed _ _)).mpr
    constructor
    · rw [identityType,proofType_image]
      exact (le_sup_left : identityPredicate A x y ≤ _).trans (Subfunctor.le_sheafify J _)
    · exact hi.trans ((le_sup_right : _ ≤ _).trans (Subfunctor.le_sheafify J _))
  rw [h] at hj
  exact hj U trivial

theorem equalityDecision_type_sub {Δ : Sheaf J (Type (max u v))}
    (A : Ty Γ) (x y : Tm A) (σ : Δ ⟶ Γ) :
    tySub (localOr (identityType A x y)
      (SplitSheafPi.pi (identityType A x y) (tySub (falseType Γ) (p (identityType A x y))))) σ =
    localOr (identityType (tySub A σ) (tmSub x σ) (tmSub y σ))
      (SplitSheafPi.pi (identityType (tySub A σ) (tmSub x σ) (tmSub y σ))
        (tySub (falseType Δ) (p (identityType (tySub A σ) (tmSub x σ) (tmSub y σ))))) := by
  simp only [localOr_sub,SplitSheafPi.substitution,identityType_sub,falseType_sub]
  erw [falseType_sub]


theorem equalityDecision_natural {Δ : Sheaf J (Type (max u v))}
    (A : Ty Γ) (hA : SheafDecidableEquality.DecidableOver (p A)) (x y : Tm A) (σ : Δ ⟶ Γ) :
    transport (equalityDecision_type_sub A x y σ) (tmSub (equalityDecision A hA x y) σ) =
      equalityDecision (tySub A σ) (SheafDecidableEquality.over_pullback (extension_pullback A σ) hA)
        (tmSub x σ) (tmSub y σ) :=
  (proposition_terms _ (localOr_proposition _ _)).elim _ _

end SquareKit.SplitSheaf

import SquareKit.SheafPredicate
import SquareKit.SheafDecidableEquality
import SquareKit.SplitSheaf

/-! Closed sheaf predicates as split proposition families, with strict substitution. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type w)}

def proofFamily (P : Subfunctor Γ.obj) : Γ.obj.Elements ⥤ Type w where
  obj x := ULift (PLift (P.obj x.obj x.val))
  map f := ↾fun hp => ⟨⟨by
    have h := P.map f.hom hp.down.down
    change P.obj _ (Γ.obj.map f.hom _) at h
    rwa [f.map_val] at h⟩⟩

def proofTotalIso (P : Subfunctor Γ.obj) :
    SplitPresheaf.extension (proofFamily P) ≅ P.toFunctor where
  hom := {app U := ↾fun x => ⟨x.1, x.2.down.down⟩}
  inv := {app U := ↾fun x => ⟨x.val, ⟨⟨x.property⟩⟩⟩}

def proofType (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) : Ty Γ where
  family := proofFamily P
  isSheaf := (Presheaf.isSheaf_of_iso_iff (J := J) (proofTotalIso P)).2
    ((isSheaf_iff_isSheaf_of_type _ _).mpr hP)

theorem proofType_substitution (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P) (σ : Δ ⟶ Γ) :
    tySub (proofType P hP) σ = proofType (P.preimage σ.hom) (SheafImage.preimage_isSheaf P σ hP) := rfl

def prove (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
    (h : ∀ U x, P.obj U x) : Tm (proofType P hP) where
  val x := ⟨⟨h x.obj x.val⟩⟩
  natural _ := rfl

def identityPredicate (A : Ty Γ) (x y : Tm A) : Subfunctor Γ.obj where
  obj U := {γ | x.val (Γ.obj.elementsMk U γ) = y.val (Γ.obj.elementsMk U γ)}
  map := by
    intro U V f γ h
    exact (x.natural (ElementFamilies.along Γ.obj f γ)).symm.trans
      ((congrArg (A.family.map (ElementFamilies.along Γ.obj f γ)) h).trans
        (y.natural (ElementFamilies.along Γ.obj f γ)))

theorem identityPredicate_closed (A : Ty Γ) (x y : Tm A) :
    SheafPredicate.Closed (identityPredicate A x y) := by
  have he : identityPredicate A x y = SheafDecidableEquality.equalizer
      (pair A (𝟙 Γ) x) (pair A (𝟙 Γ) y) := by
    ext U γ
    change (x.val (Γ.obj.elementsMk U γ) = y.val (Γ.obj.elementsMk U γ)) ↔
      ((⟨γ, x.val (Γ.obj.elementsMk U γ)⟩ : ElementFamilies.Total Γ.obj A.family U) =
        ⟨γ, y.val (Γ.obj.elementsMk U γ)⟩)
    simp
  rw [he]
  exact SheafImage.preimage_isSheaf _ _ (SheafDecidableEquality.equality_closed _)

def identityType (A : Ty Γ) (x y : Tm A) : Ty Γ :=
  proofType (identityPredicate A x y) (identityPredicate_closed A x y)

theorem identityType_sub (A : Ty Γ) (x y : Tm A) (σ : Δ ⟶ Γ) :
    tySub (identityType A x y) σ = identityType (tySub A σ) (tmSub x σ) (tmSub y σ) := rfl

def reflexivity (A : Ty Γ) (x : Tm A) : Tm (identityType A x x) :=
  prove _ _ (fun _ _ => rfl)

end SquareKit.SplitSheaf

import SquareKit.Internal.DependentJudgments.IndexedBase.Theory
import SquareKit.Internal.DependentJudgments.SheafProposition
import SquareKit.SmoothFiniteObject

/-! The indexed base is the natural-number sheaf; its family is the universal
finite-ordinal display. Arbitrary bounds and fixed numerals compare over the
original parameter sheaf with the existing finite-family constructions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothOpenSite
open CategoryTheory Limits SplitSheaf
abbrev ordinalType : Ty naturalObject := ofDisplay ordinalBound
abbrev finiteModel := SplitSheaf.model naturalObject ordinalType
abbrev naturalType (Γ : Sheaf topology Type) : Ty Γ := constant naturalObject Γ
abbrev finiteType {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) : Ty Γ :=
  tySub ordinalType (constantRead n)

theorem finiteType_sub {Γ Δ : Sheaf topology Type} (n : Tm (naturalType Γ)) (σ : Δ ⟶ Γ) :
    tySub (finiteType n) σ = finiteType (tmSub n σ) := rfl

theorem finiteType_pullback {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) :
    IsPullback (lift ordinalType (constantRead n) ≫ (displayIso ordinalBound).hom)
      (p (finiteType n)) ordinalBound (constantRead n) := by
  exact (extension_pullback ordinalType (constantRead n)).of_iso
    (Iso.refl _) (displayIso ordinalBound) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [displayIso_projection]) (by simp)

def finiteTypeIso {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) :
    extension (finiteType n) ≅ boundedFamily (constantRead n) := (finiteType_pullback n).isoPullback

theorem finiteTypeIso_projection {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) :
    (finiteTypeIso n).hom ≫ boundedProjection (constantRead n) = p (finiteType n) :=
  (finiteType_pullback n).isoPullback_hom_snd

theorem finiteType_decidableOver {Γ : Sheaf topology Type} (n : Tm (naturalType Γ)) :
    SheafDecidableEquality.DecidableOver (p (finiteType n)) :=
  SheafDecidableEquality.over_pullback (finiteType_pullback n) ordinalBound_decidableOver

local instance : PreservesFiniteLimits (constantSheaf topology Type) := by
  unfold constantSheaf
  infer_instance

def numeral {Γ : Sheaf topology Type} (n : Nat) : Tm (naturalType Γ) :=
  constantTerm naturalObject ((IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Types.isTerminalPUnit).from Γ ≫
    (constantSheaf topology Type).map (boundLabel n))

theorem numeral_sub {Γ Δ : Sheaf topology Type} (n : Nat) (σ : Δ ⟶ Γ) :
    tmSub (numeral (Γ := Γ) n) σ = numeral (Γ := Δ) n := by
  apply SplitPresheaf.Tm.ext
  have h := (IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Types.isTerminalPUnit).hom_ext
    (σ ≫ (IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Types.isTerminalPUnit).from Γ)
    ((IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Types.isTerminalPUnit).from Δ)
  funext x
  exact congrArg (fun k => ((k ≫ (constantSheaf topology Type).map (boundLabel n)).hom.app x.obj x.val)) h

private def finiteFamilyProduct (n : Nat) (Γ : Sheaf topology Type) :
    IsLimit (BinaryFan.mk (SheafRelation.fst (finiteOrdinal n) Γ) (finiteFamilyProjection n Γ)) :=
  BinaryFan.isLimitMk (fun s => SheafRelation.lift s.fst s.snd) (fun _ => rfl) (fun _ => rfl) (by
    intro s m hfst hsnd
    ext U x
    exact Prod.ext (congrArg (fun k => k.hom.app U x) hfst) (congrArg (fun k => k.hom.app U x) hsnd))

theorem finiteFamily_bound_pullback (n : Nat) (Γ : Sheaf topology Type) :
    IsPullback (SheafRelation.fst (finiteOrdinal n) Γ ≫ (constantSheaf topology Type).map (ordinalLabel n))
      (finiteFamilyProjection n Γ) ordinalBound (constantRead (numeral (Γ := Γ) n)) := by
  let ht := IsTerminal.isTerminalObj (constantSheaf topology Type) PUnit Types.isTerminalPUnit
  have hp := IsPullback.of_is_product' (finiteFamilyProduct n Γ) ht
  have he : ht.from (finiteOrdinal n) = (constantSheaf topology Type).map (ordinalToUnit n) := ht.hom_ext _ _
  rw [he] at hp
  exact hp.paste_horiz (ordinal_constant_pullback n)

def finiteNumeralIso (n : Nat) (Γ : Sheaf topology Type) :
    extension (finiteType (numeral (Γ := Γ) n)) ≅ finiteFamily n Γ :=
  finiteTypeIso (numeral n) ≪≫ (finiteFamily_bound_pullback n Γ).isoPullback.symm

theorem finiteNumeralIso_projection (n : Nat) (Γ : Sheaf topology Type) :
    (finiteNumeralIso n Γ).hom ≫ finiteFamilyProjection n Γ = p (finiteType (numeral n)) := by
  change (finiteTypeIso (numeral n)).hom ≫ (finiteFamily_bound_pullback n Γ).isoPullback.inv ≫ finiteFamilyProjection n Γ = _
  rw [(finiteFamily_bound_pullback n Γ).isoPullback_inv_snd]
  exact finiteTypeIso_projection (numeral n)

def finiteSourceModel :=
  Internal.DependentJudgments.IndexedBase.model finiteModel
    (sigmaCapability naturalObject ordinalType) (piCapability naturalObject ordinalType)
    (truncCapability naturalObject ordinalType) (predicateCodeCapability naturalObject ordinalType)
    (propositionCapability naturalObject ordinalType)
end SquareKit.SmoothOpenSite

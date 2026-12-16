import Target
import Installed
import Compare

namespace Aligned
open SquareKit.Author SquareKit.DependentTheoryMaps OpenFold SingleDraw Projects

def direct : Alignment Postcard.lang Impressions.sig where
  symbol
    | .old s => .inl s
    | .imprint => .inr ()
  child
    | .old _ => Equiv.refl _
    | .imprint => Equiv.refl _
  slot
    | .old _, _ => Equiv.refl _
    | .imprint, _ => Equiv.refl _

def project : Alignment P_Layer.user_first P_Imprint.user_lang where
  symbol
    | .inl s => some s
    | .inr () => P_Imprint.user_imprint
  child
    | .inl _ => Equiv.refl _
    | .inr () => Equiv.refl _
  slot
    | .inl _, _ => Equiv.refl _
    | .inr (), i => finCongr (by change Fin 2 at i;fin_cases i <;> rfl)

def installed : Kit P_Imprint.user_lang :=
  ⟨P_Imprint.user_direct,P_Imprint.user_code,P_Imprint.user_allCases⟩

theorem installed_direct : (restrict project installed).direct = P_Layer.user_extended.direct := by
  funext s args
  rcases s with k|⟨⟩ <;> rfl

theorem installed_code : (restrict project installed).code = P_Layer.user_extended.code := by
  funext g s args
  rcases s with k|⟨⟩ <;> rfl

theorem ordinary_code : (restrict direct Impressions.first).code = Postcard.code := by
  funext g s args
  cases s <;> rfl

theorem ordinary_direct : (restrict direct Impressions.first).direct = Postcard.direct := by
  funext s args
  cases s <;> rfl

theorem executable (t : Raw P_Layer.user_first Bool) :
    assemble P_Imprint.user_lang installed.code (project.operations.act t) =
      assemble P_Layer.user_first P_Layer.user_extended.code t := by
  rw [← installed_code]
  unfold SingleDraw.assemble
  erw [restrict_code project installed (g := Layout)]

theorem ordinary_executable (t : Postcard.Tree Bool) :
    assemble Impressions.sig Impressions.first.code (direct.operations.act t) =
      assemble Postcard.lang Postcard.code t := by
  rw [← ordinary_code]
  unfold SingleDraw.assemble
  erw [restrict_code direct Impressions.first (g := Layout)]

theorem project_values {V} (ρ : V → Command) (t : Raw P_Layer.user_first V) :
    meaningOf _ _ installed.direct V ρ (project.operations.act t) =
      meaningOf _ _ P_Layer.user_extended.direct V ρ t := by
  rw [← installed_direct]
  exact restrict_meaning project installed ρ t

theorem ordinary_values {V} (ρ : V → Command) (t : Postcard.Tree V) :
    meaningOf _ _ Impressions.first.direct V ρ (direct.operations.act t) =
      meaningOf _ _ Postcard.direct V ρ t := by
  rw [← ordinary_direct]
  exact restrict_meaning direct Impressions.first ρ t

end Aligned

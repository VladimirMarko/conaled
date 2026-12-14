import SquareKit.DependentTemplateSemantics
import Examples.NativeBitDeclarations
import Examples.NativeBitAgreement

namespace SquareKit.NativeBit.Semantics.Split
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual

variable (F : Family) (c : Choices)

def extended := (model F).augment (M := symbols) (extra c)

theorem primitive : (prior F).Implements (model F) Templates.gTemplate := by
  intro s a
  change ProjectionSymbol at s
  cases s with
  | declaration sym => cases sym <;> rfl
  | _ =>
    simp only [Templates.gTemplate, Templates.S, Templates.pack, Templates.first,
      Templates.second, Templates.split, zero_unzero]
    rfl

theorem source_eq : (prior F).augment (M := symbols) (extra c) = expanded F c := by
  unfold Algebra.augment expanded
  congr 1
  funext s a
  cases s <;> rfl

theorem translated (ρ : V → D) (t : Term V) :
    (extended F c).eval ρ (translate.act t) = (expanded F c).eval ρ t := by
  rw [← source_eq]
  exact (prior F).lifted (primitive F) (M := symbols) (extra c) ρ t

theorem preserves : (expanded F c).Agreement (extended F c) translate :=
  ⟨translated F c, rfl, rfl⟩

theorem retained : (model F).Agreement (extended F c) (includeOld target) :=
  ⟨(model F).eval_addSymbols (M := symbols) (extra c), rfl, rfl⟩

theorem rows (s : Sections F c) (l : Label target) :
    (extended F c).Valid (row target l) := by
  rcases l with entry | r
  · exact ((retained F c).valid entry.1).mpr (valid F (fun _ h => h.elim) entry.2)
  · change (extended F c).Valid (assertion target r)
    rw [← assertion_image, (preserves F c).valid]
    exact valid_rows F c s (.inr r)

theorem sound (s : Sections F c) {H : Judgment (Ext target) → Type}
    (holes : ∀ j, H j → (extended F c).Valid j)
    {j} (d : Derivation (table target) H j) : (extended F c).Valid j :=
  (extended F c).sound (rows F c s) holes d

end SquareKit.NativeBit.Semantics.Split

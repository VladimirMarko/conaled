import SquareKit.SheafPredicateCode
import SquareKit.SheafQuantifier
import SquareKit.SheafTruncation

/-! Arbitrary proposition codes and permitted truncation elimination, with
actual context substitution. No decision of the proposition is supplied. -/
noncomputable section
namespace Examples.SheafPredicateInterpretation
open CategoryTheory Opposite SquareKit SquareKit.SheafPredicate
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (Γ : Sheaf J (Type (max u v)))

abbrev singletonFamily := SplitSheaf.constant (Sheaf.terminal J Limits.Types.isTerminalPUnit) Γ

theorem singleton_code (P : Subfunctor (SplitSheaf.extension (singletonFamily Γ)).obj)
    (hP : Closed P) :
    SheafPredicateCode.holds (singletonFamily Γ)
      (SheafPredicateCode.collect (singletonFamily Γ) P hP) = P :=
  SheafPredicateCode.holds_collect _ P hP

theorem singleton_code_substitution {Δ : Sheaf J (Type (max u v))}
    (P : Subfunctor (SplitSheaf.extension (singletonFamily Γ)).obj) (hP : Closed P)
    (σ : Δ ⟶ Γ) :
    SheafPredicateCode.holds (SplitSheaf.tySub (singletonFamily Γ) σ)
      (SheafPredicateCode.substitute (singletonFamily Γ)
        (SheafPredicateCode.collect (singletonFamily Γ) P hP) σ) =
      P.preimage (SplitSheaf.lift (singletonFamily Γ) σ).hom := by
  rw [SheafPredicateCode.holds_substitution, singleton_code]

theorem singleton_code_inhabitants
    (P : Subfunctor (SplitSheaf.extension (singletonFamily Γ)).obj) (hP : Closed P) :
    SheafImage.localImage ⊤
      (inclusion (SheafPredicateCode.holds (singletonFamily Γ)
        (SheafPredicateCode.collect (singletonFamily Γ) P hP))
        (SheafPredicateCode.holds_closed _ _)) = P := by
  rw [subtype_image, singleton_code]

variable {Γ}

/-- A locally inhabited proposition can be recovered from its truncation.
This only eliminates into that same proposition display. -/
theorem proposition_truncation_beta (P : Subfunctor Γ.obj) (hP : Closed P) :
    SheafTruncation.intro (inclusion P hP) ≫
      SheafTruncation.rec (inclusion P hP) (inclusion P hP)
        (fun _ => Subtype.val_injective) (𝟙 _) (by simp) = 𝟙 _ :=
  SheafTruncation.rec_beta _ _ _ _ _

theorem proposition_truncation_pullback {Δ : Sheaf J (Type (max u v))}
    (P : Subfunctor Γ.obj) (hP : Closed P) (σ : Δ ⟶ Γ) :
    IsPullback (SheafTruncation.comparison (subtype_pullback P hP σ))
      (SheafTruncation.projection (inclusion (P.preimage σ.hom)
        (SheafImage.preimage_isSheaf P σ hP)))
      (SheafTruncation.projection (inclusion P hP)) σ :=
  SheafTruncation.comparison_pullback _

/-- On an empty-covered stage falsehood has the unique ambient section;
it is not interpreted as the constantly empty presheaf. -/
theorem empty_stage_truth {U : Cᵒᵖ} (hU : (⊥ : Sieve U.unop) ∈ J U.unop)
    (x : Γ.obj.obj U) : (bottom Γ).obj U x := (mem_bottom x).mpr hU

/-- Universal truth is tested after all restrictions, including cases with
no sections over the original stage. -/
theorem universal_condition {A : Sheaf J (Type (max u v))} (f : A ⟶ Γ)
    (P : Subfunctor A.obj) {U : Cᵒᵖ} (x : Γ.obj.obj U) :
    (all P f).obj U x ↔ ∀ {V : Cᵒᵖ} (g : U ⟶ V) (a : A.obj.obj V),
      f.hom.app V a = Γ.obj.map g x → P.obj V a := Iff.rfl

end Examples.SheafPredicateInterpretation

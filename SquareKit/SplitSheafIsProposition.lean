import SquareKit.SplitSheafTruncation
import SquareKit.SplitSheafPi

/-! Pairwise identity witnesses and proposition-valued dependent functions in sheaves. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type (max u v))}
abbrev duplicate (A : Ty Γ) : Ty (extension A) := tySub A (p A)
abbrev duplicateBody (A : Ty Γ) : Ty (extension (duplicate A)) :=
  identityType (tySub (duplicate A) (p (duplicate A)))
    (tmSub (q A) (p (duplicate A))) (q (duplicate A))
abbrev propositionType (A : Ty Γ) : Ty Γ :=
  SplitSheafPi.pi A (SplitSheafPi.pi (duplicate A) (duplicateBody A))

def propositionWitness (A : Ty Γ) (hA : IsProposition A) : Tm (propositionType A) :=
  SplitSheafPi.lam A (SplitSheafPi.lam (duplicate A)
    (prove _ _ (fun U x => (hA (Γ.obj.elementsMk U x.1.1)).elim x.1.2 x.2)))

theorem proposition_recognize (A : Ty Γ) (t : Tm (propositionType A)) : IsProposition A := by
  intro x
  constructor
  intro a b
  let d := SplitSheafPi.unlam (duplicate A) (SplitSheafPi.unlam A t)
  exact (d.val ((extension (duplicate A)).obj.elementsMk x.obj ⟨⟨x.val,a⟩,b⟩)).down.down
theorem pi_proposition (A : Ty Γ) (B : Ty (extension A))
    (hB : IsProposition B) : IsProposition (SplitSheafPi.pi A B) := by
  intro x
  constructor
  intro t s
  apply SplitPresheaf.Tm.ext
  funext y
  exact (hB _).elim _ _

theorem identityType_proposition (A : Ty Γ) (x y : Tm A) :
    IsProposition (identityType A x y) := proofType_proposition _ _

theorem propositionType_sub (A : Ty Γ) (σ : Δ ⟶ Γ) :
    tySub (propositionType A) σ = propositionType (tySub A σ) := by
  unfold propositionType
  rw [SplitSheafPi.substitution, SplitSheafPi.substitution]
  congr 1

theorem propositionType_proposition (A : Ty Γ) : IsProposition (propositionType A) :=
  pi_proposition A _ (pi_proposition (duplicate A) _ (identityType_proposition _ _ _))

theorem propositionWitness_sub (A : Ty Γ) (hA : IsProposition A) (σ : Δ ⟶ Γ) :
    transport (propositionType_sub A σ) (tmSub (propositionWitness A hA) σ) =
      propositionWitness (tySub A σ) (proposition_sub A hA σ) :=
  (proposition_terms _ (propositionType_proposition _)).elim _ _
end SquareKit.SplitSheaf

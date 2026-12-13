import Examples.SharedSigmaFilling
import Examples.CartesianSmallFamilyClassification
import SquareKit.Internal.Cubical.SmallFamilySubstitution

/-! Recovery of the chosen native sum after substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory SquareKit.Cubical
universe u

namespace PresheafTrial
open SquareKit.Cubical.Presheaf
variable {Γ Δ Θ : Context.{u}} (A : LocalFamily Γ) (B : LocalFamily (total A.family))

abbrev chosen := A.sigma B

variable (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)

def comparison : decode (raisedSub σ ≫ (chosen A B).code) ≅
    reindex (sigma A.family B.family) σ :=
  Functor.isoWhiskerLeft σ.mapElements (chosen A B).decodeCodeIso

theorem identity : comparison A B (𝟙 Γ) = (chosen A B).decodeCodeIso := rfl

theorem paste : comparison A B (τ ≫ σ) =
    Functor.isoWhiskerLeft τ.mapElements (comparison A B σ) := rfl

theorem code_twice :
    (((chosen A B).reindex σ).reindex τ).code =
      raisedSub τ ≫ raisedSub σ ≫ (chosen A B).code :=
  localFamilySystem.code_reindex_comp (chosen A B) σ τ

theorem both (x : Δ.Elements)
    (y : (decode (raisedSub σ ≫ (chosen A B).code)).obj x) :
    let z := (comparison A B σ).hom.app x y
    let v := (chosen A B).decodeCodeIso.hom.app (σ.mapElements.obj x) y
    z.1 = v.1 ∧ HEq z.2 v.2 := ⟨rfl, HEq.rfl⟩

theorem changed {I : Cube} (p : total (interval (representable.{u} I)) ⟶ Δ)
    (φ : Cofibration (representable.{u} I))
    (b : OpenBox (reindex (decode (raisedSub σ ≫ (chosen A B).code)) p) φ) :
    (chosen A B).filling.fill (p ≫ σ) φ
      (b.map (Functor.whiskerLeft p.mapElements (comparison A B σ).hom)) =
    Term.map (Functor.whiskerLeft p.mapElements (comparison A B σ).hom)
      ((decodedLocalFilling (raisedSub σ ≫ (chosen A B).code)).fill p φ b) := by
  rw [decodedLocalFilling_reindex]
  exact (chosen A B).decodeCodeIso_fill (p ≫ σ) φ b

end PresheafTrial

namespace CartesianTrial
open SquareKit.Cubical.Cartesian
variable {Γ Δ Θ : Context.{u}} (A : LocalFamily Γ) (B : LocalFamily (total A.family))

def chosen : LocalFamily Γ :=
  LocalFamily.ofFilling (sigma A.family B.family)
    (sigmaFilling A.toFilling A.toFilling_lawful B.toFilling)
    (sigmaFilling_lawful A.toFilling A.toFilling_lawful B.toFilling B.toFilling_lawful)

variable (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)

def comparison : decode (raisedSub σ ≫ (chosen A B).code) ≅
    reindex (sigma A.family B.family) σ :=
  Functor.isoWhiskerLeft σ.mapElements (chosen A B).decodeCodeIso

theorem identity : comparison A B (𝟙 Γ) = (chosen A B).decodeCodeIso := rfl

theorem paste : comparison A B (τ ≫ σ) =
    Functor.isoWhiskerLeft τ.mapElements (comparison A B σ) := rfl

theorem code_twice :
    (((chosen A B).reindex σ).reindex τ).code =
      raisedSub τ ≫ raisedSub σ ≫ (chosen A B).code :=
  localFamilySystem.code_reindex_comp (chosen A B) σ τ

theorem both (x : Δ.Elements)
    (y : (decode (raisedSub σ ≫ (chosen A B).code)).obj x) :
    let z := (comparison A B σ).hom.app x y
    let v := (chosen A B).decodeCodeIso.hom.app (σ.mapElements.obj x) y
    z.1 = v.1 ∧ HEq z.2 v.2 := ⟨rfl, HEq.rfl⟩

theorem changed {I : Cartesian.Cube} (p : total (interval (representable.{u} I)) ⟶ Δ)
    (φ : Subcontext (representable.{u} I)) (r : Term (interval (representable I)))
    (b : OpenBox (reindex (decode (raisedSub σ ≫ (chosen A B).code)) p) φ r) :
    (chosen A B).filling.fill (p ≫ σ) φ r
      (b.map (Functor.whiskerLeft p.mapElements (comparison A B σ).hom)) =
    Term.map (Functor.whiskerLeft p.mapElements (comparison A B σ).hom)
      ((decodedLocalFilling (raisedSub σ ≫ (chosen A B).code)).fill p φ r b) := by
  rw [decodedLocalFilling_reindex]
  exact (chosen A B).decodeCodeIso_fill (p ≫ σ) φ r b

end CartesianTrial

namespace PresheafTrial
open SquareKit.Cubical.Presheaf

abbrev numbers : Context.{0} where
  obj _ := ℕ
  map _ := 𝟙 ℕ

def twice : numbers ⟶ numbers where
  app _ := TypeCat.ofHom (fun (n : ℕ) => 2*n)

def increment : numbers ⟶ numbers where
  app _ := TypeCat.ofHom Nat.succ

def index : Term (constantFamily numbers ℕ) where
  val x := x.val
  property f := f.map_val

abbrev tags := LocalFamily.discrete index (fun _ => Bool)

def bonus (b : Bool) : ℕ := if b then 1 else 0

def bound : Term (constantFamily (total tags.family) ℕ) where
  val x := x.val.1 + bonus x.val.2
  property f := congrArg (fun v => v.1 + bonus v.2) f.map_val

abbrev branch := LocalFamily.discrete bound (fun n => Fin (n+1))

abbrev atTwo := numbers.elementsMk (.op ⟨0⟩) 2

def forward :
    (decode (raisedSub (twice ≫ increment) ≫ (chosen tags branch).code)).obj atTwo ≃
      (Σ b : Bool, Fin (5 + (if b then 1 else 0) + 1)) :=
  ((comparison tags branch (twice ≫ increment)).app atTwo).toEquiv

def backwards :
    (decode (raisedSub (increment ≫ twice) ≫ (chosen tags branch).code)).obj atTwo ≃
      (Σ b : Bool, Fin (6 + (if b then 1 else 0) + 1)) :=
  ((comparison tags branch (increment ≫ twice)).app atTwo).toEquiv

example : ¬ Nonempty (Fin (5+1+1) ≃ Fin (6+1+1)) := by
  rintro ⟨e⟩
  simpa using Fintype.card_congr e
end PresheafTrial
namespace CartesianTrial
open SquareKit.Cubical.Cartesian Examples.SharedSigmaFilling ClassifierExamples

def labels := LocalFamily.ofFilling (tags ctx) (tagFilling ctx) (tagFilling_lawful ctx)
def payload := LocalFamily.ofFilling (branch ctx) (bijectiveFilling (branch_restrictions ctx))
  (bijectiveFilling_lawful (branch_restrictions ctx))

theorem restored : (chosen labels payload).toFilling = filling := by
  refine (Filling.toLocal_toFilling _ (sigmaFilling_lawful _ labels.toFilling_lawful _ payload.toFilling_lawful)).trans ?_
  unfold filling sumFilling
  congr 1
  · exact Filling.toLocal_toFilling _ (tagFilling_lawful ctx)
  · exact Filling.toLocal_toFilling _ (bijectiveFilling_lawful (branch_restrictions ctx))

theorem selected_cap :
    Term.reindex ((chosen labels payload).toFilling.fill p face cap (box true 1)) (graph cap) =
      selected true 1 := by
  rw [restored]
  exact cap_recovery true 1

theorem different_caps :
    Term.reindex cap (τ ≫ σ) ≠ Term.reindex cap (σ ≫ τ) := by
  intro h
  have he := congrArg (fun v => (v.val (representableGeneric ⟨3⟩)).down (0 : Fin 1)) h
  change Dim.var (2 : Fin 3) = Dim.var (1 : Fin 3) at he
  exact (by decide : (2 : Fin 3) ≠ 1) (Dim.var.inj he)

end CartesianTrial
namespace CartesianTrial
open SquareKit.Cubical.Cartesian Examples.SharedSigmaFilling

abbrev original := chosen labels payload
abbrev change := τ ≫ σ
abbrev back := Functor.whiskerLeft p.mapElements (comparison labels payload change).inv
abbrev forth := Functor.whiskerLeft p.mapElements (comparison labels payload change).hom

def input := (box true 1).map back

theorem replay :
    original.filling.fill (p ≫ change) face cap (input.map forth) =
      Term.map forth
        ((decodedLocalFilling (raisedSub change ≫ original.code)).fill p face cap input) :=
  changed labels payload change p face cap input

end CartesianTrial

#print axioms PresheafTrial.changed
#print axioms CartesianTrial.changed
#print axioms CartesianTrial.replay

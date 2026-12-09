import SquareKit.SmoothRealPointCovers
import SquareKit.SheafDecidableEquality
import SquareKit.SheafFamily
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-! Finite ordinal objects on the smooth site, including the empty ordinal.
Sections are locally varying labels, not a finite set of global labels. -/
noncomputable section
namespace SquareKit.SmoothOpenSite
open CategoryTheory Opposite SheafDecidableEquality

def finiteOrdinal (n : Nat) : Sheaf topology Type :=
  (constantSheaf topology Type).obj (Fin n)

def finiteLabel (n : Nat) :
    (Functor.const SmoothPresentationSite.Siteᵒᵖ).obj (Fin n) ⟶ (finiteOrdinal n).obj :=
  toSheafify topology _

instance finiteLabel_locallySurjective (n : Nat) :
    Presheaf.IsLocallySurjective topology (finiteLabel n) :=
  Presheaf.isLocallySurjective_toSheafify' topology _

instance finiteLabel_locallyInjective (n : Nat) :
    Presheaf.IsLocallyInjective topology (finiteLabel n) :=
  Presheaf.isLocallyInjective_toSheafify' topology _

theorem finiteLabel_real_injective (n : Nat) :
    Function.Injective ((finiteLabel n).app (op (op (SmoothPresentationSite.free 0)))) := by
  intro i j h
  have hc := Presheaf.equalizerSieve_mem topology (finiteLabel n) i j h
  obtain ⟨V, f, hf, _⟩ := realPoint_lift _ hc (𝟙 _)
  exact hf

theorem finiteOrdinal_decidableEquality (n : Nat) : DecidableEquality (finiteOrdinal n) :=
  of_constant_labels (finiteLabel n)

theorem finiteSubtype_decidableEquality (n : Nat)
    (P : Subfunctor (finiteOrdinal n).obj) (hP : SheafPredicate.Closed P) :
    DecidableEquality (SheafPredicate.subtype P hP) :=
  subtype_decidable P hP (finiteOrdinal_decidableEquality n)

def finiteFamily (n : Nat) (Γ : Sheaf topology Type) : Sheaf topology Type :=
  SheafRelation.product (finiteOrdinal n) Γ

abbrev finiteFamilyProjection (n : Nat) (Γ : Sheaf topology Type) : finiteFamily n Γ ⟶ Γ :=
  SheafRelation.snd _ _

theorem finiteFamily_decidableOver (n : Nat) (Γ : Sheaf topology Type) :
    DecidableOver (finiteFamilyProjection n Γ) :=
  constant_over _ _ (finiteOrdinal_decidableEquality n)

theorem finiteSubfamily_decidableOver (n : Nat) (Γ : Sheaf topology Type)
    (P : Subfunctor (finiteFamily n Γ).obj) (hP : SheafPredicate.Closed P) :
    DecidableOver (SheafPredicate.inclusion P hP ≫ finiteFamilyProjection n Γ) :=
  subtype_over _ P hP (finiteFamily_decidableOver n Γ)

/-- A section of the empty ordinal forces the empty sieve to cover. -/
theorem finiteZero_section_empty {U : SmoothPresentationSite.Siteᵒᵖ}
    (x : (finiteOrdinal 0).obj.obj U) : (⊥ : Sieve U.unop) ∈ topology U.unop := by
  have h := Presheaf.imageSieve_mem topology (finiteLabel 0) x
  apply topology.superset_covering _ h
  intro V f hf
  obtain ⟨i, _⟩ := hf
  exact Fin.elim0 i

theorem finiteOne_subsingleton (U : SmoothPresentationSite.Siteᵒᵖ) :
    Subsingleton ((finiteOrdinal 1).obj.obj U) := by
  constructor
  intro x y
  have hc := topology.intersection_covering
    (Presheaf.imageSieve_mem topology (finiteLabel 1) x)
    (Presheaf.imageSieve_mem topology (finiteLabel 1) y)
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp (finiteOrdinal 1).property) _ hc).isSeparatedFor.ext
  intro V f hf
  obtain ⟨i, hi⟩ := hf.1
  obtain ⟨j, hj⟩ := hf.2
  have hij : i = j := Subsingleton.elim (show Fin 1 from i) (show Fin 1 from j)
  rw [← hi, ← hj, hij]

/-- Locally varying natural bounds and their universal finite-ordinal display. -/
def naturalObject : Sheaf topology Type := (constantSheaf topology Type).obj Nat

def ordinalElements : Sheaf topology Type :=
  (constantSheaf topology Type).obj (Σ n : Nat, Fin n)

def ordinalBound : ordinalElements ⟶ naturalObject :=
  (constantSheaf topology Type).map (↾Sigma.fst)

def ordinalElementLabel : (Functor.const SmoothPresentationSite.Siteᵒᵖ).obj
    (Σ n : Nat, Fin n) ⟶ ordinalElements.obj := toSheafify topology _

instance ordinalElementLabel_locallySurjective :
    Presheaf.IsLocallySurjective topology ordinalElementLabel :=
  Presheaf.isLocallySurjective_toSheafify' topology _

instance ordinalElementLabel_locallyInjective :
    Presheaf.IsLocallyInjective topology ordinalElementLabel :=
  Presheaf.isLocallyInjective_toSheafify' topology _

theorem ordinalBound_decidableOver : DecidableOver ordinalBound :=
  over_of_decidable _ (of_constant_labels ordinalElementLabel)

def boundedFamily {Γ : Sheaf topology Type} (n : Γ ⟶ naturalObject) : Sheaf topology Type :=
  Limits.pullback ordinalBound n

abbrev boundedProjection {Γ : Sheaf topology Type} (n : Γ ⟶ naturalObject) :
    boundedFamily n ⟶ Γ := Limits.pullback.snd ordinalBound n

theorem boundedFamily_decidableOver {Γ : Sheaf topology Type} (n : Γ ⟶ naturalObject) :
    DecidableOver (boundedProjection n) :=
  over_pullback (IsPullback.of_hasPullback ordinalBound n) ordinalBound_decidableOver

theorem boundedSubtype_decidableOver {Γ : Sheaf topology Type} (n : Γ ⟶ naturalObject)
    (P : Subfunctor (boundedFamily n).obj) (hP : SheafPredicate.Closed P) :
    DecidableOver (SheafPredicate.inclusion P hP ≫ boundedProjection n) :=
  subtype_over _ P hP (boundedFamily_decidableOver n)

end SquareKit.SmoothOpenSite

import Applications.Matroid.IdyllRetract
import Applications.Matroid.RescalingClasses
import Applications.Matroid.UniversalIdyll

/-! # An idyll representing strong rescaling classes

Here the universal property uses all finite null relations. No assertion
about generation of the null predicate by ternary relations is needed.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
open RescalingClasses (ofRep)
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)
  {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

local notation "A" => UniversalIdyll hE hi
local notation "P" => Subtype.val (universal hE hi)
local notation "u" => ofRep P (Subtype.property (universal hE hi))

/-- Normalize the universal representation, then classify it by an
endomorphism of the universal strong idyll. -/
def endomorphism : Hom A A :=
  (classify hE hi).symm (RescalingClasses.repr c u)

local notation "ρ" => endomorphism hE hi c

theorem apply_universal :
    StrongCoefficientMatroid.map ρ P = (RescalingClasses.repr c u).val :=
  congrArg Subtype.val ((classify hE hi).apply_symm_apply _)

theorem apply_orbit : RescalingClasses.map ρ u = u := by
  rw [RescalingClasses.map_ofRep,RescalingClasses.eq_iff,apply_universal]
  exact ⟨weights P c (universal hE hi).property,rfl⟩

private theorem hom_ext {f g : Hom A F}
    (h : StrongCoefficientMatroid.map f P = StrongCoefficientMatroid.map g P) : f = g :=
  (classify hE hi).injective (Subtype.ext h)

theorem idempotent : (ρ).comp ρ = ρ := by
  apply hom_ext hE hi
  rw [StrongCoefficientMatroid.map_comp,apply_universal,← RescalingClasses.repr_map,apply_orbit]

/-- The fixed elements inherit the full null predicate. -/
abbrev Carrier := IdyllRetract.Fixed ρ

local notation "B" => Carrier hE hi c

def inclusion : Hom B A := IdyllRetract.inclusion ρ

def project : Hom A B :=
  IdyllRetract.project ρ (fun x ↦ congrArg (fun f : Hom A A ↦ f x) (idempotent hE hi c))

theorem inclusion_project : (inclusion hE hi c).comp (project hE hi c) = ρ :=
  IdyllRetract.inclusion_project _ _

theorem project_inclusion : (project hE hi c).comp (inclusion hE hi c) = Hom.id B :=
  IdyllRetract.project_inclusion _ _

/-- The universal rescaling class. -/
def orbit : RescalingClasses M M.eRank.toNat B := RescalingClasses.map (project hE hi c) u

theorem inclusion_orbit : RescalingClasses.map (inclusion hE hi c) (orbit hE hi c) = u := by
  rw [orbit,← RescalingClasses.map_comp,inclusion_project,apply_orbit]

private theorem project_universal :
    StrongCoefficientMatroid.map (project hE hi c) P =
      (RescalingClasses.repr c (orbit hE hi c)).val := by
  have h : (project hE hi c).comp ρ = project hE hi c :=
    Hom.ext fun x ↦ IdyllRetract.Fixed.injective
      (congrArg (fun f : Hom A A ↦ f x) (idempotent hE hi c))
  rw [orbit,RescalingClasses.repr_map,← apply_universal,← StrongCoefficientMatroid.map_comp,h]

/-- Specialization of the universal orbit is bijective. -/
def homEquiv : Hom B F ≃ RescalingClasses M M.eRank.toNat F :=
  Equiv.ofBijective (fun f ↦ RescalingClasses.map f (orbit hE hi c)) (by
    constructor
    · intro f g he
      have h : f.comp (project hE hi c) = g.comp (project hE hi c) := by
        apply hom_ext hE hi
        change RescalingClasses.map f _ = RescalingClasses.map g _ at he
        rw [StrongCoefficientMatroid.map_comp,StrongCoefficientMatroid.map_comp,
          project_universal,← RescalingClasses.repr_map,← RescalingClasses.repr_map,he]
      simpa only [Hom.comp_assoc,project_inclusion,Hom.comp_id] using
        congrArg (fun k ↦ k.comp (inclusion hE hi c)) h
    intro a
    obtain ⟨f,hf,_⟩ := PluckerBand.Realization.initial hE hi
      (RescalingClasses.repr c a).val (RescalingClasses.repr c a).property
    refine ⟨f.comp (inclusion hE hi c),?_⟩
    change RescalingClasses.map _ _ = a
    rw [RescalingClasses.map_comp,inclusion_orbit]
    have h : RescalingClasses.map f u =
        ofRep (RescalingClasses.repr c a).val (RescalingClasses.repr c a).property :=
      RescalingClasses.eq_iff.mpr ⟨1,by rw [one_smul,hf]⟩
    rw [h,RescalingClasses.ofRep_repr])

theorem homEquiv_apply (f : Hom B F) :
    homEquiv hE hi c f = RescalingClasses.map f (orbit hE hi c) := rfl

theorem homEquiv_natural (f : Hom B F) (g : Hom F G) :
    homEquiv hE hi c (g.comp f) = RescalingClasses.map g (homEquiv hE hi c f) :=
  RescalingClasses.map_comp f g (orbit hE hi c)

/-- Restriction along the inclusion forgets the individual label scalars. -/
theorem restrict (f : Hom A F) :
    homEquiv hE hi c (f.comp (inclusion hE hi c)) =
      ofRep (classify hE hi f).val (classify hE hi f).property := by
  rw [homEquiv_apply,RescalingClasses.map_comp,inclusion_orbit]
  rfl

/-- Extension along the projection selects the normalized representative. -/
theorem extend (f : Hom B F) :
    classify hE hi (f.comp (project hE hi c)) =
      RescalingClasses.repr c (homEquiv hE hi c f) := by
  apply Subtype.ext
  change StrongCoefficientMatroid.map (f.comp (project hE hi c)) P = _
  rw [StrongCoefficientMatroid.map_comp,project_universal,homEquiv_apply,RescalingClasses.repr_map]

theorem initial (a : RescalingClasses M M.eRank.toNat F) :
    ∃! f : Hom B F, RescalingClasses.map f (orbit hE hi c) = a :=
  ⟨(homEquiv hE hi c).symm a,(homEquiv hE hi c).apply_symm_apply _,
    fun _ h ↦ (homEquiv hE hi c).injective (h.trans ((homEquiv hE hi c).apply_symm_apply _).symm)⟩

variable (hj : j ∈ bases M) (d : Choice M M.eRank.toNat)

/-- The unique map between two choices that transports the universal class. -/
def compare : Hom B (Carrier hE hj d) :=
  (homEquiv hE hi c).symm (orbit hE hj d)

theorem compare_orbit :
    RescalingClasses.map (compare hE hi c hj d) (orbit hE hi c) = orbit hE hj d :=
  (homEquiv hE hi c).apply_symm_apply _

theorem compare_inverse :
    (compare hE hj d hi c).comp (compare hE hi c hj d) = Hom.id B := by
  apply (homEquiv hE hi c).injective
  rw [homEquiv_apply,RescalingClasses.map_comp,compare_orbit,compare_orbit,homEquiv_apply,
    RescalingClasses.map_id]

theorem compare_comp {k : Fin M.eRank.toNat → E} (hk : k ∈ bases M) (a : Choice M M.eRank.toNat) :
    (compare hE hj d hk a).comp (compare hE hi c hj d) = compare hE hi c hk a := by
  apply (homEquiv hE hi c).injective
  rw [homEquiv_apply,RescalingClasses.map_comp,compare_orbit,compare_orbit,homEquiv_apply,compare_orbit]

/-- Transport along a supplied rank identity for numerical clients. -/
def homEquivAt {r : ℕ} (hr : M.eRank.toNat = r) :
    Hom B F ≃ RescalingClasses M r F :=
  hr ▸ homEquiv hE hi c

theorem homEquivAt_natural {r : ℕ} (hr : M.eRank.toNat = r) (f : Hom B F) (g : Hom F G) :
    homEquivAt hE hi c hr (g.comp f) = RescalingClasses.map g (homEquivAt hE hi c hr f) := by
  subst r
  exact homEquiv_natural hE hi c f g

/-- Agreement on fixed elements detects precisely the label orbits. -/
theorem restrict_eq_iff (f g : Hom A F) :
    f.comp (inclusion hE hi c) = g.comp (inclusion hE hi c) ↔
      ∃ t : E → Fˣ, t • (classify hE hi g).val = (classify hE hi f).val := by
  rw [← (homEquiv hE hi c).injective.eq_iff,restrict,restrict,RescalingClasses.eq_iff]

/-- Changing choices intertwines the inclusions into the two universal
idylls. In particular the image for a fixed pivot is independent of the paths. -/
theorem inclusion_compare :
    (inclusion hE hj d).comp (compare hE hi c hj d) =
      (pivot hE hj hi).comp (inclusion hE hi c) := by
  apply (homEquiv hE hi c).injective
  rw [homEquiv_natural,homEquiv_apply,compare_orbit,inclusion_orbit,
    homEquiv_natural,homEquiv_apply,inclusion_orbit,RescalingClasses.map_ofRep,
    RescalingClasses.eq_iff]
  exact ⟨1,by rw [one_smul]; exact pivot_universal hE hj hi⟩

end Applications.Matroid.StrongFoundation

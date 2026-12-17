import Applications.Matroid.RealizationIdyll
import Applications.Geometry.RealizationPoints

/-! # The universal strong idyll of a finite labelled matroid -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

private theorem base_iff (q : Chart i F) (x : Fin M.eRank.toNat → E) :
    q.project.native.IsBase (Set.range x) ↔ q.val.val x ≠ 0 :=
  (strongEquiv ⟨q.val,i,q.property.symm ▸ one_ne_zero⟩).val.isBase_range x

include hE in
theorem Data.native (p : Data i (bases M) F) : p.chart.project.native = M := by
  apply _root_.Matroid.ext_isBase (p.chart.project.native_ground.trans hE.symm)
  intro I _
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact of_not_not fun hn ↦ hx (p.property x hn)
  intro h
  obtain ⟨x,_,rfl⟩ := KrasnerRecovery.base_tuple M h
  exact (base_iff _ x).mpr (p.val.property x h).ne_zero

/-- A normalized representative of each projective class, with no
universe constraint relating the labels and coefficients. -/
def dataEquiv (hE : M.E = Set.univ) (hi : i ∈ bases M) :
    Data i (bases M) F ≃ {P : StrongCoefficientMatroid F E M.eRank.toNat // P.native = M} :=
  Equiv.ofBijective (fun p ↦ ⟨p.chart.project,p.native hE⟩) (by
    constructor
    · intro p q he
      have hc : p.chart = q.chart := Chart.project_injective (congrArg Subtype.val he)
      exact Data.ext fun x ↦ congrArg (fun c : Chart i F ↦ c.val.val x) hc
    rintro ⟨P,hP⟩
    obtain ⟨q,rfl⟩ := (Chart.covers (j := i) P).mpr (hP.symm ▸ hi)
    have hb (x) : x ∈ bases M ↔ q.val.val x ≠ 0 := by
      change M.IsBase (Set.range x) ↔ _
      rw [← base_iff q,hP]
    exact ⟨⟨⟨q,fun x hx ↦ isUnit_iff_ne_zero.mpr ((hb x).mp hx)⟩,
      fun x hx ↦ of_not_not (mt (hb x).mpr hx)⟩,rfl⟩)

def classify (hE : M.E = Set.univ) (hi : i ∈ bases M) :
    Hom (RealizationAlgebra i (bases M)) F ≃
      {P : StrongCoefficientMatroid F E M.eRank.toNat // P.native = M} :=
  (homEquiv i (bases M)).trans (dataEquiv hE hi)

include hi hE in
theorem nontrivial : Nontrivial (RealizationAlgebra i (bases M)) := by
  let P := StrongCoefficientMatroid.mk (KrasnerRecovery.coordinates M)
    (KrasnerRecovery.coordinates_strong M)
  have hp : P.native = M := KrasnerRecovery.coordinates_native M hE
  let f := (classify hE hi).symm ⟨P,hp⟩
  exact ⟨0,1,fun h ↦ zero_ne_one (f.map_zero.symm.trans ((congrArg f h).trans f.map_one))⟩

theorem classify_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]
    (f : Hom (RealizationAlgebra i (bases M)) F) (g : Hom F G) :
    (classify hE hi (g.comp f)).val =
      StrongCoefficientMatroid.map g (classify hE hi f).val := rfl

theorem classify_transition (hj : j ∈ bases M) (f : Hom (RealizationAlgebra i (bases M)) F) :
    classify hE hj (f.comp (transition i hj)) = classify hE hi f := by
  apply Subtype.ext
  change (homEquiv _ _ _).chart.project = (homEquiv _ _ _).chart.project
  rw [transition_evaluation]
  exact ((Chart.project_eq_iff _ _).mpr ⟨_,rfl⟩).symm

/-- Use the normalized algebra itself with the group structure justified
by the matroid's Krasner point. The hypotheses are part of the type
so that no group structure is inferred for a collapsed presentation. -/
def UniversalIdyll (_hE : M.E = Set.univ) (_hi : i ∈ bases M) :=
  RealizationAlgebra i (bases M)

instance : CommGroupWithZero (UniversalIdyll hE hi) :=
  let _ := nontrivial hE hi
  group i (bases M)

instance : NullRelation (UniversalIdyll hE hi) :=
  inferInstanceAs (NullRelation (RealizationAlgebra i (bases M)))

instance : Band (UniversalIdyll hE hi) :=
  inferInstanceAs (Band (RealizationAlgebra i (bases M)))

instance : Tract (UniversalIdyll hE hi) := tractOfBand _

/-- The labelled representation classified by the identity. -/
def universal :
    {P : StrongCoefficientMatroid (UniversalIdyll hE hi) E M.eRank.toNat // P.native = M} :=
  classify hE hi (Hom.id (UniversalIdyll hE hi))

theorem universal_map (f : Hom (UniversalIdyll hE hi) F) :
    StrongCoefficientMatroid.map f (universal hE hi).val = (classify hE hi f).val := rfl

/-- Initial among strong representations with this labelled support.
Only common scalar is divided out. -/
theorem initial (P : StrongCoefficientMatroid F E M.eRank.toNat) (hP : P.native = M) :
    ∃! f : Hom (UniversalIdyll hE hi) F, StrongCoefficientMatroid.map f (universal hE hi).val = P := by
  obtain ⟨f,hf⟩ := (classify hE hi).surjective ⟨P,hP⟩
  refine ⟨f,congrArg Subtype.val hf,fun g hg ↦ ?_⟩
  apply (classify hE hi).injective
  rw [hf]
  exact Subtype.ext hg

def pivot (hj : j ∈ bases M) : Hom (UniversalIdyll hE hj) (UniversalIdyll hE hi) :=
  transition i hj

theorem pivot_universal (hj : j ∈ bases M) :
    StrongCoefficientMatroid.map (pivot hE hi hj) (universal hE hj).val =
      (universal hE hi).val :=
  congrArg Subtype.val (classify_transition hE hi hj (Hom.id (UniversalIdyll hE hi)))

theorem pivot_inverse (hj : j ∈ bases M) :
    (pivot hE hi hj).comp (pivot hE hj hi) = Hom.id (UniversalIdyll hE hi) := by
  change (transition i hj).comp (transition j hi) = Hom.id (RealizationAlgebra i (bases M))
  rw [transition_comp,transition_self hi]

/-- Transport the universal representation to a given numerical rank
for clients such as four-point cross ratios. -/
def universalAt {r : ℕ} (hr : M.eRank.toNat = r) :
    StrongCoefficientMatroid (UniversalIdyll hE hi) E r :=
  hr ▸ (universal hE hi).val

theorem initial_at {r : ℕ} (hr : M.eRank.toNat = r)
    (P : StrongCoefficientMatroid F E r) (hP : P.native = M) :
    ∃! f : Hom (UniversalIdyll hE hi) F, StrongCoefficientMatroid.map f (universalAt hE hi hr) = P := by
  subst r
  exact initial hE hi P hP

end Applications.Matroid.PluckerBand.Realization

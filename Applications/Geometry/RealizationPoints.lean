import Applications.Geometry.RealizationSpace
import Applications.Geometry.OrderedFieldPoints
import Applications.Geometry.OrderedKrasnerPoints

/-! # The realization space of a labelled matroid -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients
variable {E B : Type u} {r : ℕ} {j : Fin r → E} {U : Set (Fin r → E)}
  [CommMonoidWithZero B] [NullRelation B] [Band B]

theorem fixed_primitive_iff (p : Primitive B E r) :
    Fixed U p.family ↔
      (∀ i ∈ U, IsUnit (p.val.val i)) ∧ (∀ i ∉ U, p.val.val i = 0) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hu := (p.family.line.isFrameSection_iff_unit
        (regularFrame (affineSheaf B) ⊤) _).mp (h.frame i hi)
      rw [← read_constant (p.val.val i)]
      exact hu.map (BandScheme.globalIso B).hom.toMonoidWithZeroHom
    intro i hi
    rw [← read_constant (p.val.val i)]
    exact (congrArg (BandScheme.globalIso B).hom (h.zero i hi)).trans (map_zero _)
  rintro ⟨hu,hz⟩
  constructor
  · intro i hi
    apply (p.family.line.isFrameSection_iff_unit (regularFrame (affineSheaf B) ⊤) _).mpr
    exact (hu i hi).map (BandSheaf.constant (B := B) ⊤).toMonoidWithZeroHom
  intro i hi
  change BandSheaf.constant ⊤ (p.val.val i) = 0
  rw [hz i hi,map_zero]

variable [Finite E]

theorem primitive_factors_iff (hj : j ∈ U) (p : Primitive B E r) :
    (∃ f : BandScheme.affine B ⟶ space j U,
      f ≫ ambient j U = affinePointEquiv B E r p.toClass) ↔
      (∀ i ∈ U, IsUnit (p.val.val i)) ∧ (∀ i ∉ U, p.val.val i = 0) :=
  (factors_iff (S := affineBase B) hj p.family).trans (fixed_primitive_iff p)

/-- The rank is the actual rank of the matroid. -/
def bases (M : _root_.Matroid E) : Set (Fin M.eRank.toNat → E) :=
  {i | M.IsBase (Set.range i)}

theorem exists_pivot (M : _root_.Matroid E) : (bases M).Nonempty := by
  obtain ⟨i,hi⟩ := (KrasnerRecovery.coordinates M).nonzero
  exact ⟨i,(KrasnerRecovery.coordinates_ne_zero M i).mp hi⟩

variable {M : _root_.Matroid E} {i : Fin M.eRank.toNat → E}
  {F : Type u} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

theorem fixed_native_iff (hE : M.E = Set.univ) (p : Primitive F E M.eRank.toNat) :
    Fixed (bases M) p.family ↔ p.projective.native = M := by
  let q := (strongEquiv ⟨p.val,(primitive_iff_nonzero _).mp p.property⟩).val
  have hb (x) : p.projective.native.IsBase (Set.range x) ↔ p.val.val x ≠ 0 :=
    q.isBase_range x
  rw [fixed_primitive_iff]
  constructor
  · rintro ⟨hu,hz⟩
    apply _root_.Matroid.ext_isBase (p.projective.native_ground.trans hE.symm)
    intro I _
    constructor
    · rintro ⟨x,rfl,hx⟩
      exact of_not_not fun hn => hx (hz x hn)
    intro h
    obtain ⟨x,_,rfl⟩ := KrasnerRecovery.base_tuple M h
    exact (hb x).mpr (hu x h).ne_zero
  intro h
  constructor
  · intro x hx
    apply isUnit_iff_ne_zero.mpr
    rw [← hb,h]
    exact hx
  intro x hx
  by_contra hn
  have he := (hb x).mpr hn
  rw [h] at he
  exact hx he

theorem native_factors_iff (hE : M.E = Set.univ) (hi : i ∈ bases M)
    (g : BandScheme.affine F ⟶ geometry E M.eRank.toNat) :
    (∃ f : BandScheme.affine F ⟶ space i (bases M), f ≫ ambient i (bases M) = g) ↔
      (idyllPointEquiv g).native = M := by
  obtain ⟨p,rfl⟩ := (affinePointEquiv F E _).surjective g
  refine Quotient.inductionOn p ?_
  intro q
  rw [idyllPointEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (factors_iff (S := affineBase F) hi q.family).trans (fixed_native_iff hE q)

def projectiveEquiv (hE : M.E = Set.univ) (hi : i ∈ bases M) :
    (BandScheme.affine F ⟶ space i (bases M)) ≃
      {p : StrongCoefficientMatroid F E M.eRank.toNat // p.native = M} :=
  Equiv.ofBijective (fun f => ⟨idyllPointEquiv (f ≫ ambient i (bases M)),
    (native_factors_iff hE hi _).mp ⟨f,rfl⟩⟩) (by
      constructor
      · intro f g h
        exact (cancel_mono (ambient i (bases M))).mp
          (idyllPointEquiv.injective (congrArg Subtype.val h))
      rintro ⟨p,hp⟩
      obtain ⟨g,rfl⟩ := idyllPointEquiv.surjective p
      obtain ⟨f,rfl⟩ := (native_factors_iff hE hi g).mpr hp
      exact ⟨f,rfl⟩)

theorem projectiveEquiv_map {G : Type u} [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]
    (hE : M.E = Set.univ) (hi : i ∈ bases M) (f : Hom F G)
    (g : BandScheme.affine F ⟶ space i (bases M)) :
    (projectiveEquiv hE hi (BandScheme.specMap f ≫ g)).val =
      StrongCoefficientMatroid.map f (projectiveEquiv hE hi g).val := by
  change idyllPointEquiv ((_ ≫ _) ≫ _) = _
  rw [Category.assoc,idyllPointEquiv_naturality]
  rfl

section Field
open FieldPlucker
variable {D K : Type u} [Fintype D] [Field K] {N : _root_.Matroid D}
  {x : Fin N.eRank.toNat → D}

/-- Rank-r row subspaces realizing the given labelled matroid. -/
def subspaceEquiv (hD : N.E = Set.univ) (hx : x ∈ bases N) :
    (BandScheme.affine K ⟶ space x (bases N)) ≃
      {W : RankSubspace K D N.eRank.toNat // (ofSubspace W).native = N} :=
  (projectiveEquiv hD hx).trans (FieldPlucker.subspaceEquiv.subtypeEquiv (by
    intro p
    change _ ↔ (ofSubspace (toSubspace p)).native = _
    rw [ofSubspace_toSubspace]))

theorem subspaceEquiv_apply (hD : N.E = Set.univ) (hx : x ∈ bases N)
    (g : BandScheme.affine K ⟶ space x (bases N)) :
    (subspaceEquiv hD hx g).val = fieldPointEquiv (g ≫ ambient x (bases N)) := rfl

end Field

section Krasner
variable {D : Type} [Finite D] {N : _root_.Matroid D} {x : Fin N.eRank.toNat → D}

abbrev uniqueKrasner (hD : N.E = Set.univ) (hx : x ∈ bases N) :
    Unique (BandScheme.affine Krasner ⟶ space x (bases N)) := by
  let p := StrongCoefficientMatroid.mk (KrasnerRecovery.coordinates N)
    (KrasnerRecovery.coordinates_strong N)
  letI : Unique {q : StrongCoefficientMatroid Krasner D N.eRank.toNat // q.native = N} :=
    { default := ⟨p,KrasnerRecovery.coordinates_native N hD⟩
      uniq q := Subtype.ext (KrasnerRecovery.native_injective
        (q.property.trans (KrasnerRecovery.coordinates_native N hD).symm)) }
  exact (projectiveEquiv hD hx).unique

theorem krasner_native (hD : N.E = Set.univ) (hx : x ∈ bases N)
    (g : BandScheme.affine Krasner ⟶ space x (bases N)) :
    (krasnerPointEquiv (g ≫ ambient x (bases N))).val = N :=
  (projectiveEquiv hD hx g).property

end Krasner
/-- Use a supplied rank without casting tuples or coordinates in the client. -/
theorem native_factors_at (hE : M.E = Set.univ) (hr : M.eRank.toNat = r)
    (hj : M.IsBase (Set.range j)) (g : BandScheme.affine F ⟶ geometry E r) :
    (∃ f : BandScheme.affine F ⟶ space j {x | M.IsBase (Set.range x)},
      f ≫ ambient j {x | M.IsBase (Set.range x)} = g) ↔ (idyllPointEquiv g).native = M := by
  subst r
  exact native_factors_iff hE (i := j) hj g

end Applications.Matroid.PluckerBand.Realization

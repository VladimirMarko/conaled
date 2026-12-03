import Applications.Matroid.PluckerCharts
import Applications.Matroid.BandLocalization

/-! Coordinate changes on the six all-band Plücker charts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCharts
open Coefficients Coefficients.Band
universe u v
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

theorem quadric_scale (q : Coordinate → B) (a : B) :
    quadric (fun i => q i * a) = (quadric q).map (a * a * ·) := by
  simp only [quadric, Multiset.map_cons, Multiset.map_zero]
  congr 1
  · ac_rfl
  congr 1
  · ac_rfl
  congr 1
  ac_rfl

/-- Normalize at a unit coordinate; every other coordinate may be a nonunit or zero. -/
def Chart.rechart {j : Coordinate} (q : Chart j B) (k : Coordinate)
    (h : IsUnit (q.val k)) : Chart k B :=
  ⟨fun i => q.val i * (↑h.unit⁻¹ : B), by
    constructor
    · exact h.mul_val_inv
    · rw [quadric_scale]
      exact Band.scale _ q.property.2⟩

@[simp] theorem Chart.rechart_apply {j : Coordinate} (q : Chart j B) (k : Coordinate)
    (h : IsUnit (q.val k)) (i : Coordinate) :
    (q.rechart k h).val i = q.val i * (↑h.unit⁻¹ : B) := rfl

theorem Chart.rechart_old_unit {j : Coordinate} (q : Chart j B) (k : Coordinate)
    (h : IsUnit (q.val k)) : IsUnit ((q.rechart k h).val j) := by
  simpa only [Chart.rechart_apply, q.property.1, one_mul] using h.unit⁻¹.isUnit

/-- The inverse ratio restores all coordinates, including zero coordinates. -/
theorem Chart.rechart_rechart {j : Coordinate} (q : Chart j B) (k : Coordinate)
    (h : IsUnit (q.val k)) :
    (q.rechart k h).rechart j (q.rechart_old_unit k h) = q := by
  apply Subtype.ext
  funext i
  have hu : (q.rechart_old_unit k h).unit = h.unit⁻¹ := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Chart.rechart_apply, q.property.1, one_mul]
  change (q.val i * (↑h.unit⁻¹ : B)) *
    (↑(q.rechart_old_unit k h).unit⁻¹ : B) = q.val i
  rw [hu]
  simp [mul_assoc]

theorem Chart.rechart_unit {j : Coordinate} (q : Chart j B) (k l : Coordinate)
    (hk : IsUnit (q.val k)) (hl : IsUnit (q.val l)) :
    IsUnit ((q.rechart k hk).val l) := hl.mul hk.unit⁻¹.isUnit

/-- Two successive ratios agree with the direct ratio on a triple overlap. -/
theorem Chart.rechart_triple {j : Coordinate} (q : Chart j B) (k l : Coordinate)
    (hk : IsUnit (q.val k)) (hl : IsUnit (q.val l)) :
    (q.rechart k hk).rechart l (q.rechart_unit k l hk hl) = q.rechart l hl := by
  apply Subtype.ext
  funext i
  have hu : (q.rechart_unit k l hk hl).unit = hl.unit * hk.unit⁻¹ := by
    apply Units.ext
    rfl
  change (q.val i * (↑hk.unit⁻¹ : B)) *
    (↑(q.rechart_unit k l hk hl).unit⁻¹ : B) = q.val i * (↑hl.unit⁻¹ : B)
  rw [hu, mul_inv_rev, inv_inv, Units.val_mul]
  rw [mul_assoc, ← mul_assoc (↑hk.unit⁻¹ : B) (↑hk.unit : B), Units.inv_mul, one_mul]

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

theorem Chart.rechart_map {j : Coordinate} (q : Chart j B) (k : Coordinate)
    (h : IsUnit (q.val k)) (f : Hom B C) :
    (q.rechart k h).map f = (q.map f).rechart k (h.map f.toMonoidWithZeroHom) := by
  apply Subtype.ext
  funext i
  have hu : (h.map f.toMonoidWithZeroHom).unit = Units.map f.toMonoidHom h.unit := by
    apply Units.ext
    rfl
  change f (q.val i * (↑h.unit⁻¹ : B)) =
    f (q.val i) * (↑(h.map f.toMonoidWithZeroHom).unit⁻¹ : C)
  rw [hu, map_mul]
  rfl

/-- Independent points on an overlap retain the unit condition. -/
def OverlapPoint (j k : Coordinate) (B : Type u) [CommMonoidWithZero B]
    [NullRelation B] [Band B] := {q : Chart j B // IsUnit (q.val k)}

def OverlapPoint.map {j k : Coordinate} (q : OverlapPoint j k B) (f : Hom B C) :
    OverlapPoint j k C := ⟨q.val.map f, q.property.map f.toMonoidWithZeroHom⟩

def overlapPointEquiv (j k : Coordinate) : OverlapPoint j k B ≃ OverlapPoint k j B where
  toFun q := ⟨q.val.rechart k q.property, q.val.rechart_old_unit k q.property⟩
  invFun q := ⟨q.val.rechart j q.property, q.val.rechart_old_unit j q.property⟩
  left_inv q := Subtype.ext (q.val.rechart_rechart k q.property)
  right_inv q := Subtype.ext (q.val.rechart_rechart j q.property)

theorem overlapPointEquiv_natural (j k : Coordinate) (q : OverlapPoint j k B)
    (f : Hom B C) :
    (overlapPointEquiv j k q).map f = overlapPointEquiv j k (q.map f) :=
  Subtype.ext (q.val.rechart_map k q.property f)

/-- The overlap in chart j is its actual band localization at coordinate k. -/
abbrev OverlapAlgebra (j k : Coordinate) :=
  BandLocalization.Carrier (Submonoid.powers (coordinate j k))

def overlapCoordinate (j k i : Coordinate) : OverlapAlgebra j k :=
  BandLocalization.of _ (coordinate j i)

omit [Band B] in
theorem isUnit_powers_iff {A : Type v} [CommMonoidWithZero A] [NullRelation A]
    (f : Hom A B) (a : A) :
    (∀ s : Submonoid.powers a, IsUnit (f s)) ↔ IsUnit (f a) := by
  constructor
  · intro h
    exact h ⟨a, Submonoid.mem_powers a⟩
  · intro h s
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, map_pow]
    exact h.pow n

/-- Localization and presentation universal properties recover independent overlap points. -/
def overlapHomEquiv (j k : Coordinate) :
    Hom (OverlapAlgebra j k) B ≃ OverlapPoint j k B :=
  (BandLocalization.homEquiv _).trans
    { toFun := fun f => ⟨homEquiv j f.val, (isUnit_powers_iff f.val _).mp f.property⟩
      invFun := fun q => ⟨(homEquiv j).symm q.val,
        (isUnit_powers_iff _ _).mpr (by
          simpa only [homEquiv_symm_coordinate] using q.property)⟩
      left_inv := fun f => Subtype.ext ((homEquiv j).symm_apply_apply f.val)
      right_inv := fun q => Subtype.ext ((homEquiv j).apply_symm_apply q.val) }

@[simp] theorem overlapHomEquiv_apply (j k : Coordinate)
    (f : Hom (OverlapAlgebra j k) B) (i : Coordinate) :
    (overlapHomEquiv j k f).val.val i = f (overlapCoordinate j k i) := rfl

@[simp] theorem overlapHomEquiv_symm_coordinate (j k : Coordinate)
    (q : OverlapPoint j k B) (i : Coordinate) :
    (overlapHomEquiv j k).symm q (overlapCoordinate j k i) = q.val.val i := by
  exact congrArg (fun p : OverlapPoint j k B => p.val.val i)
    ((overlapHomEquiv j k).apply_symm_apply q)

theorem overlapHomEquiv_natural (j k : Coordinate) (f : Hom (OverlapAlgebra j k) B)
    (g : Hom B C) : overlapHomEquiv j k (g.comp f) = (overlapHomEquiv j k f).map g := rfl

/-- The ratio transition is the represented map of the actual localized bands. -/
def transition (j k : Coordinate) : Hom (OverlapAlgebra k j) (OverlapAlgebra j k) :=
  (overlapHomEquiv k j).symm
    (overlapPointEquiv j k (overlapHomEquiv j k (Hom.id _)))

theorem transition_coordinate (j k i : Coordinate) :
    transition j k (overlapCoordinate k j i) = overlapCoordinate j k i *
      (↑(overlapHomEquiv j k (Hom.id _)).property.unit⁻¹ : OverlapAlgebra j k) := by
  rw [transition, overlapHomEquiv_symm_coordinate]
  rfl

theorem transition_evaluation (j k : Coordinate) (f : Hom (OverlapAlgebra j k) B) :
    overlapHomEquiv k j (f.comp (transition j k)) =
      overlapPointEquiv j k (overlapHomEquiv j k f) := by
  rw [overlapHomEquiv_natural, transition, Equiv.apply_symm_apply,
    overlapPointEquiv_natural]
  rfl

theorem transition_inverse (j k : Coordinate) :
    (transition j k).comp (transition k j) = Hom.id (OverlapAlgebra j k) := by
  apply (overlapHomEquiv j k).injective
  rw [transition_evaluation, transition, Equiv.apply_symm_apply]
  exact (overlapPointEquiv j k).symm_apply_apply _

/-- Both denominators are retained on a triple overlap. -/
def TriplePoint (j k l : Coordinate) (B : Type u) [CommMonoidWithZero B]
    [NullRelation B] [Band B] := {q : OverlapPoint j k B // IsUnit (q.val.val l)}

def TriplePoint.map {j k l : Coordinate} (q : TriplePoint j k l B) (f : Hom B C) :
    TriplePoint j k l C := ⟨q.val.map f, q.property.map f.toMonoidWithZeroHom⟩

def TriplePoint.rotate {j k l : Coordinate} (q : TriplePoint j k l B) :
    TriplePoint k l j B :=
  ⟨⟨q.val.val.rechart k q.val.property,
      q.val.val.rechart_unit k l q.val.property q.property⟩,
    q.val.val.rechart_old_unit k q.val.property⟩

theorem TriplePoint.rotate_map {j k l : Coordinate} (q : TriplePoint j k l B)
    (f : Hom B C) : q.rotate.map f = (q.map f).rotate :=
  Subtype.ext (Subtype.ext (q.val.val.rechart_map k q.val.property f))

theorem TriplePoint.rotate_three {j k l : Coordinate} (q : TriplePoint j k l B) :
    q.rotate.rotate.rotate = q := by
  apply Subtype.ext
  apply Subtype.ext
  have h : q.rotate.rotate.val = overlapPointEquiv j l ⟨q.val.val, q.property⟩ :=
    Subtype.ext (q.val.val.rechart_triple k l q.val.property q.property)
  calc
    _ = (overlapPointEquiv l j (overlapPointEquiv j l ⟨q.val.val, q.property⟩)).val :=
      congrArg (fun r => (overlapPointEquiv l j r).val) h
    _ = q.val.val := congrArg Subtype.val ((overlapPointEquiv j l).symm_apply_apply _)

/-- A triple overlap is a second actual localization, not just a point predicate. -/
abbrev TripleAlgebra (j k l : Coordinate) :=
  BandLocalization.Carrier (Submonoid.powers (overlapCoordinate j k l))

def tripleCoordinate (j k l i : Coordinate) : TripleAlgebra j k l :=
  BandLocalization.of _ (overlapCoordinate j k i)

def tripleHomEquiv (j k l : Coordinate) :
    Hom (TripleAlgebra j k l) B ≃ TriplePoint j k l B :=
  (BandLocalization.homEquiv _).trans
    { toFun := fun f => ⟨overlapHomEquiv j k f.val,
        (isUnit_powers_iff f.val _).mp f.property⟩
      invFun := fun q => ⟨(overlapHomEquiv j k).symm q.val,
        (isUnit_powers_iff _ _).mpr (by
          simpa only [overlapHomEquiv_symm_coordinate] using q.property)⟩
      left_inv := fun f => Subtype.ext ((overlapHomEquiv j k).symm_apply_apply f.val)
      right_inv := fun q => Subtype.ext ((overlapHomEquiv j k).apply_symm_apply q.val) }

@[simp] theorem tripleHomEquiv_apply (j k l : Coordinate)
    (f : Hom (TripleAlgebra j k l) B) (i : Coordinate) :
    (tripleHomEquiv j k l f).val.val.val i = f (tripleCoordinate j k l i) := rfl

@[simp] theorem tripleHomEquiv_symm_coordinate (j k l : Coordinate)
    (q : TriplePoint j k l B) (i : Coordinate) :
    (tripleHomEquiv j k l).symm q (tripleCoordinate j k l i) = q.val.val.val i := by
  exact congrArg (fun p : TriplePoint j k l B => p.val.val.val i)
    ((tripleHomEquiv j k l).apply_symm_apply q)

theorem tripleHomEquiv_natural (j k l : Coordinate) (f : Hom (TripleAlgebra j k l) B)
    (g : Hom B C) : tripleHomEquiv j k l (g.comp f) =
      (tripleHomEquiv j k l f).map g := rfl

def tripleTransition (j k l : Coordinate) :
    Hom (TripleAlgebra k l j) (TripleAlgebra j k l) :=
  (tripleHomEquiv k l j).symm (tripleHomEquiv j k l (Hom.id _)).rotate

theorem tripleTransition_coordinate (j k l i : Coordinate) :
    tripleTransition j k l (tripleCoordinate k l j i) = tripleCoordinate j k l i *
      (↑(tripleHomEquiv j k l (Hom.id _)).val.property.unit⁻¹ : TripleAlgebra j k l) := by
  rw [tripleTransition, tripleHomEquiv_symm_coordinate]
  rfl

theorem tripleTransition_evaluation (j k l : Coordinate)
    (f : Hom (TripleAlgebra j k l) B) :
    tripleHomEquiv k l j (f.comp (tripleTransition j k l)) =
      (tripleHomEquiv j k l f).rotate := by
  rw [tripleHomEquiv_natural, tripleTransition, Equiv.apply_symm_apply,
    TriplePoint.rotate_map]
  rfl

/-- The actual three localized ratio maps satisfy the cocycle around a triple overlap. -/
theorem tripleTransition_cocycle (j k l : Coordinate) :
    ((tripleTransition j k l).comp (tripleTransition k l j)).comp
      (tripleTransition l j k) = Hom.id (TripleAlgebra j k l) := by
  apply (tripleHomEquiv j k l).injective
  rw [tripleTransition_evaluation, tripleTransition_evaluation, tripleTransition,
    Equiv.apply_symm_apply, TriplePoint.rotate_three]

/-- Restrict a pair overlap to the triple overlap in the same chart. -/
def pairToTriple (j k l : Coordinate) : Hom (OverlapAlgebra j k) (TripleAlgebra j k l) :=
  BandLocalization.unit _

/-- The other pair overlap includes by the same universal coordinate sections. -/
def otherPairToTriple (j k l : Coordinate) :
    Hom (OverlapAlgebra j l) (TripleAlgebra j k l) :=
  (overlapHomEquiv j l).symm
    ⟨(tripleHomEquiv j k l (Hom.id _)).val.val,
      (tripleHomEquiv j k l (Hom.id _)).property⟩

@[simp] theorem otherPairToTriple_coordinate (j k l i : Coordinate) :
    otherPairToTriple j k l (overlapCoordinate j l i) = tripleCoordinate j k l i := by
  exact overlapHomEquiv_symm_coordinate j l _ i

/-- The triple transition restricts the already constructed pair transition. -/
theorem transition_restriction (j k l : Coordinate) :
    (tripleTransition j k l).comp (otherPairToTriple k l j) =
      (pairToTriple j k l).comp (transition j k) := by
  apply (overlapHomEquiv k j).injective
  rw [transition_evaluation]
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change tripleTransition j k l (otherPairToTriple k l j (overlapCoordinate k j i)) = _
  rw [otherPairToTriple_coordinate, tripleTransition_coordinate]
  rfl

end Applications.Matroid.PluckerCharts

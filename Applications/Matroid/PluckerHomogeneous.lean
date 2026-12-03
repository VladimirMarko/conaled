import Applications.Matroid.LaurentBand
import Applications.Matroid.PluckerChartOverlap

/-! # The homogeneous Plücker band and its localized charts

The six generators have degree one. Degrees are defined by a coefficientwise
Laurent coaction before any comparison with normalized charts.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerHomogeneous
open Coefficients Coefficients.Band PluckerCharts
universe u v

/-- Only the quadric is imposed, with no coordinate normalization. -/
def relations (s : Multiset (FreeBand.Carrier Coordinate)) : Prop :=
  s = quadric (FreeBand.generator Coordinate)
abbrev Algebra := FreeBand.Presented relations
def coordinate (i : Coordinate) : Algebra :=
  (NullIdeal.generated relations).quotientMap (FreeBand.generator Coordinate i)

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
/-- Homogeneous points permit every tuple satisfying the quadric, including zero. -/
def Point (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {q : Coordinate → B // IsNull (quadric q)}

def homEquiv : Hom Algebra B ≃ Point B :=
  (FreeBand.presentedHomEquiv relations).trans
    { toFun := fun q => ⟨q.val, by
        have h := q.property _ rfl
        simpa only [quadric_map, FreeBand.evaluate_generator] using h⟩
      invFun := fun q => ⟨q.val, by
        rintro s rfl
        simpa only [quadric_map, FreeBand.evaluate_generator] using q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
@[simp] theorem homEquiv_apply (f : Hom Algebra B) (i : Coordinate) :
    (homEquiv f).val i = f (coordinate i) := rfl
@[simp] theorem homEquiv_symm_coordinate (q : Point B) (i : Coordinate) :
    homEquiv.symm q (coordinate i) = q.val i :=
  congrArg (fun q : Point B => q.val i) (homEquiv.apply_symm_apply q)
@[ext] theorem hom_ext {f g : Hom Algebra B} (h : ∀ i, f (coordinate i) = g (coordinate i)) : f = g := by
  apply homEquiv.injective
  exact Subtype.ext (funext h)
theorem coordinate_quadric : IsNull (quadric coordinate) :=
  (homEquiv (Hom.id Algebra)).property

/-- Every term of the quadric has twice the coordinate degree, with its sign retained. -/
theorem quadric_monomial (q : Coordinate → B) (n : ℤ) :
    quadric (fun i => LaurentBand.monomial B (q i) n) =
      (quadric q).map (fun a => LaurentBand.monomial B a (n+n)) := by
  have hn : negative (1 : LaurentBand.Carrier B) = LaurentBand.monomial B (negative 1) 0 := by
    rw [← LaurentBand.monomial_one, LaurentBand.negative_monomial]
  simp only [quadric, Multiset.map_cons, Multiset.map_zero, hn,
    LaurentBand.monomial_mul, zero_add]

/-- The coaction records degrees independently of normalized-chart coordinates. -/
def coaction : Hom Algebra (LaurentBand.Carrier Algebra) := homEquiv.symm
  ⟨fun i => LaurentBand.monomial Algebra (coordinate i) 1, by
    rw [quadric_monomial]
    exact LaurentBand.null_monomial Algebra coordinate_quadric (1+1)⟩
@[simp] theorem coaction_coordinate (i : Coordinate) :
    coaction (coordinate i) = LaurentBand.monomial Algebra (coordinate i) 1 :=
  homEquiv_symm_coordinate _ i

/-- Degree membership is the Laurent coaction equation, not a normalized image. -/
def IsHomogeneous (n : ℤ) (x : Algebra) : Prop :=
  coaction x = LaurentBand.monomial Algebra x n
@[simp] theorem homogeneous_zero (n : ℤ) : IsHomogeneous n 0 := by
  simp [IsHomogeneous]
@[simp] theorem homogeneous_one : IsHomogeneous 0 1 := by
  simp [IsHomogeneous]
theorem homogeneous_coordinate (i : Coordinate) : IsHomogeneous 1 (coordinate i) :=
  coaction_coordinate i
theorem homogeneous_mul {n m : ℤ} {x y : Algebra}
    (hx : IsHomogeneous n x) (hy : IsHomogeneous m y) : IsHomogeneous (n+m) (x*y) := by
  change coaction (x*y) = _
  rw [coaction.map_mul, hx, hy, LaurentBand.monomial_mul]
theorem homogeneous_negative {n : ℤ} {x : Algebra} (hx : IsHomogeneous n x) :
    IsHomogeneous n (negative x) := by
  change coaction (negative x) = _
  rw [coaction.map_bandNegative, hx, LaurentBand.negative_monomial]
theorem homogeneous_disjoint {n m : ℤ} {x : Algebra}
    (hn : IsHomogeneous n x) (hm : IsHomogeneous m x) (hne : n ≠ m) : x = 0 :=
  ((LaurentBand.monomial_eq_iff Algebra x x n m).mp (hn.symm.trans hm)).2.resolve_right hne

/-- Each degree component of an original null sum remains null. -/
theorem null_components {s : Multiset Algebra} (hs : IsNull s) (n : ℤ) :
    IsNull (s.map (fun x => LaurentBand.coeff Algebra n (coaction x))) := by
  have h := coaction.map_null hs n
  change IsNull ((s.map coaction).map (LaurentBand.coeff Algebra n)) at h
  rw [Multiset.map_map] at h
  exact h

/-- The degree pieces of the independently constructed grading. -/
def pieces (n : ℤ) : Set Algebra := {x | IsHomogeneous n x}

/-- Every coefficient has a nonnegative degree, unless it is zero in all degrees. -/
theorem homogeneous_exists (x : Algebra) : ∃ n : ℕ, IsHomogeneous n x := by
  let π := (NullIdeal.generated relations).projection
  have hm (d : Coordinate →₀ ℕ) : ∃ n : ℕ, IsHomogeneous n (π (FreeBand.monomial d)) := by
    induction d using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add d e hd he =>
      obtain ⟨n,hn⟩ := hd
      obtain ⟨m,hm⟩ := he
      exact ⟨n+m, by simpa only [FreeBand.monomial_add, π.map_mul, Nat.cast_add] using homogeneous_mul hn hm⟩
    | single i n =>
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨m,hm⟩ := ih
        refine ⟨m+1, ?_⟩
        rw [Finsupp.single_add, FreeBand.monomial_add, π.map_mul]
        exact homogeneous_mul hm (homogeneous_coordinate i)
  obtain ⟨a,rfl⟩ := (NullIdeal.generated relations).quotientMap_surjective x
  induction a using WithZero.recZeroCoe with
  | zero => exact ⟨0, by simp⟩
  | coe a =>
    obtain ⟨s,d⟩ := a
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hm d.toAdd
    · have he : (((-1,d) : ℤˣ × Multiplicative (Coordinate →₀ ℕ)) : FreeBand.Carrier Coordinate) =
          FreeBand.epsilon Coordinate * FreeBand.monomial d.toAdd := by
        simp [FreeBand.epsilon, FreeBand.monomial, ← WithZero.coe_mul]
      obtain ⟨n,hn⟩ := hm d.toAdd
      refine ⟨n, ?_⟩
      change IsHomogeneous n (π _)
      rw [he, π.map_mul, FreeBand.hom_epsilon, mul_comm, ← negative_eq_mul]
      exact homogeneous_negative hn

/-- Forgetting the Laurent degree is a left inverse to the coaction. -/
theorem counit (x : Algebra) : LaurentBand.evaluate (Hom.id Algebra) 1 (coaction x) = x := by
  have h : (LaurentBand.evaluate (Hom.id Algebra) 1).comp coaction = Hom.id Algebra := by
    apply hom_ext
    intro i
    simp
  exact congrArg (fun f : Hom Algebra Algebra => f x) h

/-- Componentwise nullity is an equivalence, including carrier identifications. -/
theorem null_components_iff (s : Multiset Algebra) :
    IsNull s ↔ ∀ n : ℤ, IsNull (s.map (fun x => LaurentBand.coeff Algebra n (coaction x))) := by
  constructor
  · exact fun hs n => null_components hs n
  · intro h
    have hs : IsNull (s.map coaction) := by
      intro n
      simpa only [Multiset.map_map, Function.comp_def] using h n
    have he := (LaurentBand.evaluate (Hom.id Algebra) 1).map_null hs
    change IsNull ((s.map coaction).map (LaurentBand.evaluate (Hom.id Algebra) 1)) at he
    simpa only [Multiset.map_map, Function.comp_def, counit, Multiset.map_id'] using he

/-- The imposed quadric is a null multiset whose three terms all have degree two. -/
theorem quadric_terms_homogeneous (x : Algebra) (hx : x ∈ quadric coordinate) : IsHomogeneous 2 x := by
  simp only [quadric, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact homogeneous_mul (homogeneous_coordinate .p12) (homogeneous_coordinate .p34)
  · exact homogeneous_mul (homogeneous_mul (homogeneous_negative homogeneous_one)
      (homogeneous_coordinate .p13)) (homogeneous_coordinate .p24)
  · exact homogeneous_mul (homogeneous_coordinate .p14) (homogeneous_coordinate .p23)

end Applications.Matroid.PluckerHomogeneous

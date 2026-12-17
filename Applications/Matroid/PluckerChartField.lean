import Applications.Matroid.PluckerCharts
import Applications.Matroid.FieldGrassmannian

/-! # Field-like normalized charts and alternating Plücker coordinates -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCharts.FieldChart
open Coefficients

/-- The six increasing ordered pairs of the four fixed labels. -/
def pair : Coordinate → (Fin 2 → Fin 4)
  | .p12 => ![0,1]
  | .p13 => ![0,2]
  | .p14 => ![0,3]
  | .p23 => ![1,2]
  | .p24 => ![1,3]
  | .p34 => ![2,3]

/- The ordering argument needs only a sign squaring to one, null opposite
pairs and stability of null sums under that sign. Keeping these explicit
lets the band cone use the same argument without a tract instance. -/
namespace Signed
variable {F : Type*} [CommMonoidWithZero F] (ε : F)

/-- Alternating extension of six coordinates, with repeated labels sent to zero. -/
def ordered (q : Coordinate → F) : Fin 4 → Fin 4 → F
  | 0,1 => q .p12
  | 0,2 => q .p13
  | 0,3 => q .p14
  | 1,2 => q .p23
  | 1,3 => q .p24
  | 2,3 => q .p34
  | 1,0 => ε * q .p12
  | 2,0 => ε * q .p13
  | 3,0 => ε * q .p14
  | 2,1 => ε * q .p23
  | 3,1 => ε * q .p24
  | 3,2 => ε * q .p34
  | _,_ => 0

@[simp] theorem ordered_self (q : Coordinate → F) (a : Fin 4) : ordered ε q a a = 0 := by
  fin_cases a <;> rfl

variable (square : ε * ε = 1)
include square in
theorem ordered_swap (q : Coordinate → F) (a b : Fin 4) :
    ordered ε q b a = ε * ordered ε q a b := by
  fin_cases a <;> fin_cases b <;>
    simp [ordered, ← mul_assoc, square]

@[simp] theorem ordered_pair (q : Coordinate → F) (j : Coordinate) :
    ordered ε q (pair j 0) (pair j 1) = q j := by
  cases j <;> rfl

/-- The rank-two three-term relation on four ordered labels. -/
def relation (q : Coordinate → F) (a b c d : Fin 4) : Multiset F :=
  ordered ε q a b * ordered ε q c d ::ₘ
  ε * ordered ε q a c * ordered ε q b d ::ₘ
  ordered ε q a d * ordered ε q b c ::ₘ 0

variable [NullRelation F] [NullLaws F]
  (pair_null : ∀ a : F, IsNull (a ::ₘ ε * a ::ₘ 0))
  (scale : ∀ {s : Multiset F}, IsNull s → IsNull (s.map (ε * ·)))

include pair_null in
private theorem relation_repeat_1 (q : Coordinate → F) (a c d : Fin 4) : IsNull (relation ε q a a c d) := by
  have h := pair_null (ordered ε q a c * ordered ε q a d)
  simpa only [ordered_self, mul_zero, zero_mul, relation, mul_assoc, mul_left_comm, mul_comm, Multiset.cons_swap, null_zero_cons] using h

include square pair_null in
private theorem relation_repeat_2 (q : Coordinate → F) (a b d : Fin 4) : IsNull (relation ε q a b a d) := by
  unfold relation
  rw [ordered_swap ε square q a b]
  have h := pair_null (ordered ε q a b * ordered ε q a d)
  simpa only [ordered_self, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm, Multiset.cons_swap, null_zero_cons] using h

include square pair_null in
private theorem relation_repeat_3 (q : Coordinate → F) (a b c : Fin 4) : IsNull (relation ε q a b c a) := by
  unfold relation
  rw [ordered_swap ε square q a c, ordered_swap ε square q a b]
  have h := pair_null (ordered ε q a b * ordered ε q a c)
  have hc (t : F) : ε * (ε * t) = t := by
    rw [← mul_assoc, square, one_mul]
  simpa only [ordered_self, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm, hc, Multiset.cons_swap, null_zero_cons] using h

include pair_null in
private theorem relation_repeat_4 (q : Coordinate → F) (a b d : Fin 4) : IsNull (relation ε q a b b d) := by
  have h := pair_null (ordered ε q a b * ordered ε q b d)
  simpa only [ordered_self, mul_zero, zero_mul, relation, mul_assoc, mul_left_comm, mul_comm, Multiset.cons_swap, null_zero_cons] using h

include square pair_null in
private theorem relation_repeat_5 (q : Coordinate → F) (a b c : Fin 4) : IsNull (relation ε q a b c b) := by
  unfold relation
  rw [ordered_swap ε square q b c]
  have h := pair_null (ordered ε q a b * ordered ε q b c)
  simpa only [ordered_self, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm, Multiset.cons_swap, null_zero_cons] using h

include pair_null in
private theorem relation_repeat_6 (q : Coordinate → F) (a b c : Fin 4) : IsNull (relation ε q a b c c) := by
  have h := pair_null (ordered ε q a c * ordered ε q b c)
  simpa only [ordered_self, mul_zero, zero_mul, relation, mul_assoc, mul_left_comm, mul_comm, Multiset.cons_swap, null_zero_cons] using h

omit [NullLaws F] in
include square scale in
/-- Cyclic rotation preserves the three-term null relation. -/
theorem relation_rotate (q : Coordinate → F) (a b c d : Fin 4) (h : IsNull (relation ε q a b c d)) :
    IsNull (relation ε q b c d a) := by
  have hn := scale h
  unfold relation at *
  rw [ordered_swap ε square q a d, ordered_swap ε square q a c, ordered_swap ε square q a b]
  have cancel (t : F) : ε * (ε * t) = t := by
    rw [← mul_assoc, square, one_mul]
  simpa only [Multiset.map_cons, Multiset.map_zero, mul_assoc, mul_left_comm, mul_comm,
    cancel, square, mul_one, Multiset.cons_swap] using hn

omit [NullLaws F] in
include square scale in
private theorem relation_distinct_zero (q : Coordinate → F) (hq : IsNull (relation ε q 0 1 2 3)) (b c d : Fin 4)
    (hab : 0 ≠ b) (hac : 0 ≠ c) (had : 0 ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsNull (relation ε q 0 b c d) := by
  have hn := scale hq
  simp only [relation, ordered] at hq
  simp only [relation, ordered, Multiset.map_cons, Multiset.map_zero] at hn
  have cancel (t : F) : ε * (ε * t) = t := by
    rw [← mul_assoc, square, one_mul]
  fin_cases b <;> try contradiction
  all_goals fin_cases c <;> try contradiction
  all_goals fin_cases d <;> try contradiction
  all_goals simp [relation, ordered, -Multiset.cons_zero]
  all_goals first
    | simpa only [mul_assoc, mul_left_comm, mul_comm, cancel, square, mul_one, Multiset.cons_swap] using hq
    | simpa only [mul_assoc, mul_left_comm, mul_comm, cancel, square, mul_one, Multiset.cons_swap] using hn

include square pair_null scale in
/-- The single six-coordinate quadric supplies every ordered rank-two relation. -/
theorem relation_null_of_ordered (q : Coordinate → F) (hq : IsNull (relation ε q 0 1 2 3))
    (a b c d : Fin 4) : IsNull (relation ε q a b c d) := by
  by_cases hab : a = b
  · subst b; exact relation_repeat_1 ε pair_null q a c d
  by_cases hac : a = c
  · subst c; exact relation_repeat_2 ε square pair_null q a b d
  by_cases had : a = d
  · subst d; exact relation_repeat_3 ε square pair_null q a b c
  by_cases hbc : b = c
  · subst c; exact relation_repeat_4 ε pair_null q a b d
  by_cases hbd : b = d
  · subst d; exact relation_repeat_5 ε square pair_null q a b c
  by_cases hcd : c = d
  · subst d; exact relation_repeat_6 ε pair_null q a b c
  have hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by omega
  rcases hz with rfl | rfl | rfl | rfl
  · exact relation_distinct_zero ε square scale q hq b c d hab hac had hbc hbd hcd
  · have h := relation_distinct_zero ε square scale q hq c d a hbc hbd (Ne.symm hab) hcd (Ne.symm hac) (Ne.symm had)
    have rotate := relation_rotate ε square scale q
    exact rotate _ _ _ _ (rotate _ _ _ _ (rotate _ _ _ _ h))
  · have h := relation_distinct_zero ε square scale q hq d a b hcd (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd) hab
    exact relation_rotate ε square scale q _ _ _ _ (relation_rotate ε square scale q _ _ _ _ h)
  · have h := relation_distinct_zero ε square scale q hq a b c (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) hab hac hbc
    exact relation_rotate ε square scale q _ _ _ _ h

omit [NullLaws F] in
include square in
/-- The same positional calculation works for the band sign and the tract sign. -/
theorem terms_iff (q : Coordinate → F) (p : (Fin 2 → Fin 4) → F)
    (hv : ∀ z, p z = ordered ε q (z 0) (z 1)) (x : Fin 3 → Fin 4) (y : Fin 1 → Fin 4) :
    NullFamily (fun i : Fin 3 =>
      ε ^ (i.val+1) * p (x ∘ i.succAbove) * p (Fin.cons (x i) y)) ↔
    IsNull (relation ε q (x 0) (x 1) (y 0) (x 2)) := by
  have hu : (Finset.univ : Finset (Fin 3)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 0) := by decide
  unfold NullFamily
  rw [hu]
  simp only [Multiset.map_cons, Multiset.map_zero]
  simp only [hv]
  change IsNull ((ε ^ 1 * ordered ε q (x 1) (x 2) * ordered ε q (x 0) (y 0)) ::ₘ
    (ε ^ 2 * ordered ε q (x 0) (x 2) * ordered ε q (x 1) (y 0)) ::ₘ
    (ε ^ 3 * ordered ε q (x 0) (x 1) * ordered ε q (x 2) (y 0)) ::ₘ 0) ↔ _
  rw [relation, ordered_swap ε square q (x 2) (y 0)]
  simp only [pow_succ, pow_zero, square, one_mul]
  apply iff_of_eq
  congr 1
  simp only [mul_comm, mul_left_comm, mul_assoc, Multiset.cons_swap]

end Signed

variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

theorem negative_one_eq_epsilon [Band F] : Band.negative (1 : F) = Tract.epsilon :=
  Tract.eq_epsilon (Band.null_pair 1)

/- Retain the tract equation lemmas for clients using simp only [ordered].
The shared proofs below check definitional agreement with Signed.ordered. -/
def ordered (q : Coordinate → F) : Fin 4 → Fin 4 → F
  | 0,1 => q .p12
  | 0,2 => q .p13
  | 0,3 => q .p14
  | 1,2 => q .p23
  | 1,3 => q .p24
  | 2,3 => q .p34
  | 1,0 => Tract.epsilon * q .p12
  | 2,0 => Tract.epsilon * q .p13
  | 3,0 => Tract.epsilon * q .p14
  | 2,1 => Tract.epsilon * q .p23
  | 3,1 => Tract.epsilon * q .p24
  | 3,2 => Tract.epsilon * q .p34
  | _,_ => 0

@[simp] theorem ordered_self (q : Coordinate → F) (a : Fin 4) : ordered q a a = 0 :=
  Signed.ordered_self _ _ _

theorem ordered_swap (q : Coordinate → F) (a b : Fin 4) :
    ordered q b a = Tract.epsilon * ordered q a b :=
  Signed.ordered_swap _ Tract.epsilon_mul_self q a b

@[simp] theorem ordered_pair (q : Coordinate → F) (j : Coordinate) :
    ordered q (pair j 0) (pair j 1) = q j := Signed.ordered_pair _ _ _

/-- Normalization supplies the nonzero coordinate of the alternating extension. -/
def alternating (q : Coordinate → F) (j : Coordinate) (hj : q j = 1) :
    PluckerCoordinates F (Fin 4) 2 where
  toFun x := ordered q (x 0) (x 1)
  nonzero := ⟨pair j, by rw [ordered_pair, hj]; exact one_ne_zero⟩
  repeated x i k hik hx := by
    fin_cases i <;> fin_cases k <;> simp_all
  swap x i k hik := by
    fin_cases i <;> fin_cases k <;> simp_all
    all_goals exact ordered_swap q (x 0) (x 1)

@[simp] theorem alternating_apply (q : Coordinate → F) (j : Coordinate) (hj : q j = 1)
    (x : Fin 2 → Fin 4) : alternating q j hj x = ordered q (x 0) (x 1) := rfl

variable [Band F]

def coordinates {j : Coordinate} (q : Chart j F) : PluckerCoordinates F (Fin 4) 2 :=
  alternating q.val j q.property.1

@[simp] theorem coordinates_pair {j : Coordinate} (q : Chart j F) (i : Coordinate) :
    coordinates q (pair i) = q.val i := ordered_pair _ _

/-- Every two-label tuple is determined by its two entries. -/
theorem tuple_eta (x : Fin 2 → Fin 4) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

omit [Band F] in
theorem pair_swap (p : PluckerCoordinates F (Fin 4) 2) (a b : Fin 4) :
    p ![b,a] = Tract.epsilon * p ![a,b] := by
  have h := p.swap ![a,b] 0 1 (by decide)
  simpa using h

omit [Band F] in
@[simp] theorem pair_self (p : PluckerCoordinates F (Fin 4) 2) (a : Fin 4) :
    p ![a,a] = 0 := p.repeated ![a,a] 0 1 (by decide) rfl

omit [Band F] in
/-- Alternation reconstructs every ordered coordinate from the six increasing pairs. -/
theorem ordered_extract (p : PluckerCoordinates F (Fin 4) 2) (a b : Fin 4) :
    ordered (fun i => p (pair i)) a b = p ![a,b] := by
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact (pair_self p _).symm | exact (pair_swap p _ _).symm

omit [Band F] in
/-- The six increasing coordinates determine an alternating rank-two coordinate system. -/
theorem coordinates_ext {p q : PluckerCoordinates F (Fin 4) 2}
    (h : ∀ i, p (pair i) = q (pair i)) : p = q := by
  ext x
  rw [← tuple_eta x, ← ordered_extract, ← ordered_extract]
  exact congrArg (fun f => ordered f (x 0) (x 1)) (funext h)

def relation (q : Coordinate → F) (a b c d : Fin 4) : Multiset F :=
  ordered q a b * ordered q c d ::ₘ
  Tract.epsilon * ordered q a c * ordered q b d ::ₘ
  ordered q a d * ordered q b c ::ₘ 0

omit [Band F] in
section
private theorem scale_sign {s : Multiset F} (h : IsNull s) :
    IsNull (s.map (Tract.epsilon * ·)) :=
  Tract.scale (Units.mk0 Tract.epsilon Tract.epsilon_ne_zero) h

theorem relation_rotate (q : Coordinate → F) (a b c d : Fin 4) (h : IsNull (relation q a b c d)) :
    IsNull (relation q b c d a) :=
  Signed.relation_rotate _ Tract.epsilon_mul_self scale_sign q a b c d h

/-- The tuple convention places the singleton in the third position. -/
theorem relationTerms_iff (p : PluckerCoordinates F (Fin 4) 2) (x : Fin 3 → Fin 4) (y : Fin 1 → Fin 4) :
    NullFamily (p.relationTerms x y) ↔
      IsNull (relation (fun i => p (pair i)) (x 0) (x 1) (y 0) (x 2)) := by
  apply Signed.terms_iff _ Tract.epsilon_mul_self (fun i => p (pair i)) p.toFun _ x y
  intro z
  change p z = ordered (fun i => p (pair i)) (z 0) (z 1)
  rw [ordered_extract, tuple_eta]

/-- The native Strong relation is precisely the ordered three-term relation. -/
theorem strong_iff_relation (p : PluckerCoordinates F (Fin 4) 2) : p.Strong ↔
    ∀ a b c d, IsNull (relation (fun i => p (pair i)) a b c d) := by
  let q : Coordinate → F := fun i => p (pair i)
  change p.Strong ↔ ∀ a b c d, IsNull (relation q a b c d)
  constructor
  · intro h a b c d
    exact (relationTerms_iff p ![a,b,d] ![c]).mp (h _ _)
  · intro h x y
    exact (relationTerms_iff p x y).mpr (h _ _ _ _)

/-- The single six-coordinate quadric supplies every ordered rank-two relation. -/
theorem relation_null_of_ordered (q : Coordinate → F) (hq : IsNull (relation q 0 1 2 3))
    (a b c d : Fin 4) : IsNull (relation q a b c d) :=
  Signed.relation_null_of_ordered _ Tract.epsilon_mul_self Tract.null_pair scale_sign q hq a b c d

end

theorem relation_null (q : Coordinate → F) (hq : IsNull (quadric q))
    (a b c d : Fin 4) : IsNull (relation q a b c d) := by
  apply relation_null_of_ordered
  simpa only [relation, ordered, quadric, negative_one_eq_epsilon] using hq

/-- Every field-like chart point gives the existing full strong GP coordinate system. -/
theorem coordinates_strong {j : Coordinate} (q : Chart j F) : (coordinates q).Strong := by
  rw [strong_iff_relation]
  simpa only [coordinates_pair] using relation_null q.val q.property.2

/-- Recover the six-coordinate quadric from any native strong coordinate system. -/
theorem extract_quadric (p : PluckerCoordinates F (Fin 4) 2) (hp : p.Strong) :
    IsNull (quadric (fun i => p (pair i))) := by
  have h := (strong_iff_relation p).mp hp 0 1 2 3
  simpa only [relation, ordered, quadric, negative_one_eq_epsilon] using h

/-- Normalized strong coordinate systems are specified independently of chart points. -/
def Normalized (j : Coordinate) :=
  {p : PluckerCoordinates F (Fin 4) 2 // p.Strong ∧ p (pair j) = 1}

/-- The six-coordinate chart and native normalized strong coordinates recover each other. -/
def normalizedEquiv (j : Coordinate) : Chart j F ≃ Normalized (F := F) j where
  toFun q := ⟨coordinates q, coordinates_strong q, by simpa using q.property.1⟩
  invFun p := ⟨fun i => p.val (pair i), p.property.2, extract_quadric p.val p.property.1⟩
  left_inv q := by apply Subtype.ext; funext i; exact coordinates_pair q i
  right_inv p := by apply Subtype.ext; apply coordinates_ext; intro i; exact coordinates_pair _ i

/-- The actual projective strong-coordinate class of a normalized chart point. -/
def projective {j : Coordinate} (q : Chart j F) : StrongCoefficientMatroid F (Fin 4) 2 :=
  StrongCoefficientMatroid.mk (coordinates q) (coordinates_strong q)

/-- Normalization removes the single projective scalar without identifying distinct points. -/
theorem projective_injective (j : Coordinate) : Function.Injective (projective (F := F) (j := j)) := by
  intro q r h
  obtain ⟨u,hu⟩ := StrongCoefficientMatroid.mk_eq_mk.mp h
  have hj := congrArg (fun p : PluckerCoordinates F (Fin 4) 2 => p (pair j)) hu
  simp only [PluckerCoordinates.scale_apply, coordinates_pair, q.property.1, r.property.1,
    mul_one] at hj
  have hunit : u = 1 := Units.ext hj.symm
  rw [hunit, PluckerCoordinates.scale_one] at hu
  apply Subtype.ext
  funext i
  simpa only [coordinates_pair] using
    congrArg (fun p : PluckerCoordinates F (Fin 4) 2 => p (pair i)) hu

variable {G : Type*} [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

omit [Band F] [Band G] in
theorem ordered_map (f : Hom F G) (q : Coordinate → F) (a b : Fin 4) :
    ordered (fun i => f (q i)) a b = f (ordered q a b) := by
  fin_cases a <;> fin_cases b <;> simp [ordered, map_mul, f.map_epsilon]

/-- Coefficient change agrees on every ordered coordinate. -/
theorem coordinates_map (f : Hom F G) {j : Coordinate} (q : Chart j F) :
    coordinates (q.map f) = (coordinates q).map f := by
  ext x
  exact ordered_map f q.val (x 0) (x 1)

/-- Coefficient change on independently specified normalized strong coordinates. -/
def Normalized.map {j : Coordinate} (f : Hom F G) (p : Normalized (F := F) j) :
    Normalized (F := G) j :=
  ⟨p.val.map f, p.property.1.map f, by
    simp only [PluckerCoordinates.map_apply, p.property.2, f.map_one]⟩

/-- The two presentations have the same natural coefficient action. -/
theorem normalizedEquiv_natural (j : Coordinate) (f : Hom F G) (q : Chart j F) :
    normalizedEquiv j (q.map f) = (normalizedEquiv j q).map f := by
  apply Subtype.ext
  exact coordinates_map f q

/-- Projectivization commutes with the existing strong-coordinate coefficient map. -/
theorem projective_map (f : Hom F G) {j : Coordinate} (q : Chart j F) :
    projective (q.map f) = StrongCoefficientMatroid.map f (projective q) := by
  unfold projective
  rw [StrongCoefficientMatroid.map_mk]
  congr 1
  exact coordinates_map f q

variable {k K : Type*} [Field k] [Field K]

/-- The existing strong-coordinate equivalence assigns the actual rank-two subspace. -/
def subspace {j : Coordinate} (q : Chart j k) : FieldPlucker.RankSubspace k (Fin 4) 2 :=
  FieldPlucker.subspaceEquiv (projective q)

/-- Distinct normalized field points remain distinct subspaces. -/
theorem subspace_injective (j : Coordinate) : Function.Injective (subspace (k := k) (j := j)) :=
  FieldPlucker.subspaceEquiv.injective.comp (projective_injective j)

/-- The subspace comparison follows the native scalar-extension operation. -/
theorem subspace_map (f : k →+* K) {j : Coordinate} (q : Chart j k) :
    subspace (q.map (Hom.ofRingHom f)) = FieldPlucker.scalarExtend f (subspace q) := by
  unfold subspace
  rw [projective_map]
  exact FieldPlucker.toSubspace_map f (projective q)

/-- Native Grassmannians here retain the row subspace and have quotient rank 4-2. -/
def grassmannian {j : Coordinate} (q : Chart j k) :
    Module.Grassmannian k (Fin 4 → k) 2 := FieldPlucker.toGrassmannian (subspace q)

/-- Its underlying submodule is the recovered row subspace, not a dependency kernel. -/
@[simp] theorem grassmannian_submodule {j : Coordinate} (q : Chart j k) :
    (grassmannian q).toSubmodule = (subspace q).val := rfl

end Applications.Matroid.PluckerCharts.FieldChart

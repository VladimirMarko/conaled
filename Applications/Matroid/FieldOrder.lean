import Applications.Matroid.Sign
import Mathlib.Algebra.Order.Ring.Ordering.Basic

/-! # Field orderings as coefficient maps to the tract of signs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.SignTract
variable {K L : Type*} [Field K] [Field L]

/-- The nonnegative cone of a field ordering in Mathlib. -/
abbrev Ordering (K : Type*) [Field K] := {P : RingPreordering K // P.IsOrdering}

theorem map_neg (f : Hom K SignType) (x : K) : f (-x) = -f x := by
  have hn : f (-1) = -1 := by
    rw [← field_epsilon, f.map_epsilon, epsilon]
  rw [← neg_one_mul, f.map_mul, hn, neg_one_mul]

private theorem add_closed (f : Hom K SignType) {x y : K}
    (hx : f x ≠ -1) (hy : f y ≠ -1) : f (x + y) ≠ -1 := by
  have h : IsNull (f x ::ₘ f y ::ₘ f (-(x+y)) ::ₘ 0) := by
    have h := f.map_null (show IsNull (x ::ₘ y ::ₘ -(x+y) ::ₘ 0) by simp [← add_assoc])
    simp only [Multiset.map_cons, Multiset.map_zero] at h
    exact h
  intro he
  rw [map_neg, he, neg_neg] at h
  simp [null_iff, Ne.symm hx, Ne.symm hy] at h

def cone (f : Hom K SignType) : RingPreordering K :=
  RingPreordering.mk' {x | f x ≠ -1} (add_closed f)
    (by
      intro x y hx hy
      change f x ≠ -1 at hx
      change f y ≠ -1 at hy
      change f (x*y) ≠ -1
      rw [f.map_mul]
      generalize f x = a at *
      generalize f y = b at *
      cases a <;> cases b <;> simp_all)
    (by
      intro x
      change f (x*x) ≠ -1
      rw [f.map_mul]
      cases f x <;> decide)
    (by change ¬f (-1) ≠ -1; rw [map_neg, f.map_one]; simp)

theorem mem_cone (f : Hom K SignType) (x : K) : x ∈ cone f ↔ f x ≠ -1 := Iff.rfl

private def ofTotal (P : RingPreordering K) (h : ∀ x, x ∈ P ∨ -x ∈ P) : Ordering K :=
  ⟨P, by
    have : HasMemOrNegMem P := ⟨h⟩
    exact { toHasMemOrNegMem := inferInstance, toIsPrime := inferInstance }⟩

def ordering (f : Hom K SignType) : Ordering K :=
  ofTotal (cone f) fun x ↦ by
    rw [mem_cone, mem_cone, map_neg]
    cases f x <;> decide

namespace Ordering
variable (P : Ordering K)

theorem total (x : K) : x ∈ P.val ∨ -x ∈ P.val := by
  let := P.property
  exact mem_or_neg_mem P.val x

open Classical in
def value (x : K) : SignType := if x = 0 then 0 else if x ∈ P.val then 1 else -1

@[simp] theorem value_zero : P.value 0 = 0 := by simp [value]

theorem value_eq_one {x : K} (hx : x ≠ 0) (hp : x ∈ P.val) : P.value x = 1 := by
  simp [value, hx, hp]

theorem value_neg (x : K) : P.value (-x) = -P.value x := by
  by_cases hx : x = 0
  · simp [hx]
  have h : -x ∈ P.val ↔ x ∉ P.val :=
    ⟨fun hn hp ↦ hx (RingPreordering.eq_zero_of_mem_of_neg_mem hp hn),
      (P.total x).resolve_left⟩
  simp only [value, neg_eq_zero, hx]
  by_cases hp : x ∈ P.val <;> simp [h, hp]

theorem value_mul (x y : K) : P.value (x*y) = P.value x * P.value y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have pos {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (pa : a ∈ P.val) (pb : b ∈ P.val) :
      P.value (a*b) = P.value a * P.value b := by
    rw [P.value_eq_one ha pa, P.value_eq_one hb pb,
      P.value_eq_one (mul_ne_zero ha hb) (mul_mem pa pb), one_mul]
  rcases P.total x with px | px <;> rcases P.total y with py | py
  · exact pos hx hy px py
  · simpa [value_neg] using pos hx (neg_ne_zero.mpr hy) px py
  · simpa [value_neg] using pos (neg_ne_zero.mpr hx) hy px py
  · simpa [value_neg] using pos (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy) px py

theorem value_ne_neg_one (x : K) : P.value x ≠ -1 ↔ x ∈ P.val := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hp : x ∈ P.val <;> simp [value, hx, hp]

private theorem no_positive {s : Multiset K} (hs : s.sum = 0)
    (hn : -1 ∉ s.map P.value) : 1 ∉ s.map P.value := by
  intro h
  obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hall : ∀ a ∈ t, a ∈ P.val := by
    intro a ha
    exact (P.value_ne_neg_one a).mp fun e ↦ hn (Multiset.mem_map.mpr
      ⟨a, Multiset.mem_cons_of_mem ha, e⟩)
  have ht : t.sum ∈ P.val := multiset_sum_mem t hall
  rw [Multiset.sum_cons] at hs
  rw [eq_neg_of_add_eq_zero_right hs] at ht
  have hp := (P.value_ne_neg_one (-x)).mpr ht
  rw [value_neg, he] at hp
  exact hp rfl

theorem null {s : Multiset K} (hs : IsNull s) : IsNull (s.map P.value) := by
  rw [null_iff]
  have h : s.sum = 0 := hs
  constructor
  · exact fun hp ↦ by_contra fun hn ↦ P.no_positive h hn hp
  · intro hn
    by_contra hp
    have hs' : (s.map Neg.neg).sum = 0 := by
      rw [Multiset.sum_map_neg', h, neg_zero]
    have hm : (s.map Neg.neg).map P.value = (s.map P.value).map Neg.neg := by
      simp [Multiset.map_map, value_neg]
    apply P.no_positive hs'
    · rw [hm]
      simpa [Multiset.mem_map, neg_eq_iff_eq_neg] using hp
    · rw [hm]
      exact Multiset.mem_map.mpr ⟨-1, hn, neg_neg _⟩

def hom : Hom K SignType where
  toFun := P.value
  map_zero' := P.value_zero
  map_one' := P.value_eq_one one_ne_zero (one_mem _)
  map_mul' := P.value_mul
  map_null := P.null

@[simp] theorem hom_apply (x : K) : P.hom x = P.value x := rfl

end Ordering

/-- The coefficient map and its nonnegative cone determine each other. -/
def orderingEquiv : Hom K SignType ≃ Ordering K where
  toFun := ordering
  invFun := Ordering.hom
  left_inv f := by
    classical
    ext x
    by_cases hx : x = 0
    · simp [hx]
    have hn := mt (f.map_eq_zero_iff x).mp hx
    change (ordering f).value x = f x
    simp only [Ordering.value, ordering, ofTotal, mem_cone, ite_eq_right hx]
    revert hn
    generalize f x = a
    cases a <;> decide
  right_inv P := by
    apply Subtype.ext
    apply SetLike.ext
    exact P.value_ne_neg_one

theorem mem_pullback (f : K →+* L) (g : Hom L SignType) (x : K) :
    x ∈ (orderingEquiv (g.comp (Hom.ofRingHom f))).val ↔ f x ∈ (orderingEquiv g).val :=
  Iff.rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Use the given order of K for coefficient change. -/
def nonnegative (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Ordering K :=
  ofTotal (RingPreordering.mk' {x : K | 0 ≤ x} (fun h k ↦ add_nonneg h k) (fun h k ↦ mul_nonneg h k)
    (fun x ↦ mul_self_nonneg x) (not_le.mpr neg_one_lt_zero))
    (fun x ↦ (le_total 0 x).imp_right neg_nonneg.mpr)

def signMap (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Hom K SignType :=
  (nonnegative K).hom

theorem signMap_apply (x : K) : signMap K x = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sign_eq_neg_one_iff.mpr hx]
    exact not_not.mp (mt ((nonnegative K).value_ne_neg_one x).mp (not_le.mpr hx))
  · simp [hx]
  · rw [sign_eq_one_iff.mpr hx]
    exact (nonnegative K).value_eq_one hx.ne' hx.le

end Applications.Matroid.Coefficients.SignTract

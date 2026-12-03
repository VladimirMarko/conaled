import Applications.Matroid.Coefficients
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic

/-! # Laurent monomial bands

The quotient identifies zero in every degree. Nullity is coefficientwise in
the original band, including when products of nonzero coefficients vanish.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped Classical
namespace Applications.Matroid.Coefficients
section Partition
variable {X I C : Type*} [CommMonoidWithZero C] [NullRelation C] [Band C]
private theorem null_map_ite_add (p : X → Prop) (f : X → C) (s : Multiset X)
    (t : Multiset C) :
    IsNull (s.map (fun x => if p x then f x else 0) + t) ↔
      IsNull ((s.filter p).map f + t) := by
  induction s using Multiset.induction_on generalizing t with
  | empty => simp
  | @cons a s ih =>
    by_cases h : p a
    · simpa [h, Multiset.cons_add, Multiset.add_cons] using ih (f a ::ₘ t)
    · simpa [h] using ih t

theorem null_map_ite_iff (p : X → Prop) (f : X → C) (s : Multiset X) :
    IsNull (s.map (fun x => if p x then f x else 0)) ↔ IsNull ((s.filter p).map f) := by
  simpa using null_map_ite_add p f s 0

/-- Reassemble a finite sum from null fibers without using fusion or subtraction. -/
theorem null_of_fibers (d : X → I) (f : X → C) (s : Multiset X)
    (h : ∀ i, IsNull ((s.filter (fun x => d x = i)).map f)) : IsNull (s.map f) := by
  have aux (t : Finset I) : ∀ s : Multiset X, (∀ x ∈ s, d x ∈ t) →
      (∀ i, IsNull ((s.filter (fun x => d x = i)).map f)) → IsNull (s.map f) := by
    induction t using Finset.induction_on with
    | empty =>
      intro s hs _
      have hz : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
      simp [hz]
    | @insert i t hi ih =>
      intro s hs hn
      let r := s.filter (fun x => d x ≠ i)
      have hr : ∀ x ∈ r, d x ∈ t := by
        intro x hx
        obtain ⟨hx,hne⟩ := Multiset.mem_filter.mp hx
        exact (Finset.mem_insert.mp (hs x hx)).resolve_left hne
      have hnr : ∀ j, IsNull ((r.filter (fun x => d x = j)).map f) := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [r, Multiset.filter_filter]
        · have he : r.filter (fun x => d x = j) = s.filter (fun x => d x = j) := by
            simp only [r, Multiset.filter_filter]
            congr 1
            funext x
            exact propext (by constructor; exact And.left; intro hx; exact ⟨hx,by simpa [hx] using hj⟩)
          rw [he]
          exact hn j
      have he : s = s.filter (fun x => d x = i) + r := by
        exact (Multiset.filter_add_not _ _).symm
      rw [he, Multiset.map_add]
      exact Band.add (hn i) (ih r hr hnr)
  exact aux (s.map d).toFinset s (by intro x hx; simpa using Multiset.mem_map.mpr ⟨x,hx,rfl⟩) h
end Partition
end Applications.Matroid.Coefficients

namespace Applications.Matroid.Coefficients.LaurentBand
universe u v
variable (A : Type u) [CommMonoidWithZero A]
def congruence : Con (A × Multiplicative ℤ) where
  r a b := a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2)
  iseqv := {
    refl := fun a => ⟨rfl, Or.inr rfl⟩
    symm := fun ⟨h,k⟩ => ⟨h.symm, k.elim (fun z => Or.inl (h ▸ z)) (fun e => Or.inr e.symm)⟩
    trans := by
      rintro a b c ⟨h,k⟩ ⟨h',k'⟩
      exact ⟨h.trans h', k.elim Or.inl (fun e => k'.elim (fun z => Or.inl (h.symm ▸ z)) (fun e' => Or.inr (e.trans e')))⟩ }
  mul' := by
    rintro a b c d ⟨h,k⟩ ⟨h',k'⟩
    refine ⟨congrArg₂ (· * ·) h h', ?_⟩
    rcases k with z | e
    · exact Or.inl (by simp [z])
    rcases k' with z | e'
    · exact Or.inl (by simp [z])
    · exact Or.inr (congrArg₂ (· * ·) e e')
def Carrier := (congruence A).Quotient
instance : CommMonoid (Carrier A) := inferInstanceAs (CommMonoid (congruence A).Quotient)
def monomial (a : A) (n : ℤ) : Carrier A := (congruence A).mk' (a, Multiplicative.ofAdd n)
instance : Zero (Carrier A) := ⟨monomial A 0 0⟩
theorem monomial_eq_iff (a b : A) (n m : ℤ) :
    monomial A a n = monomial A b m ↔ a = b ∧ (a = 0 ∨ n = m) := by
  exact (congruence A).eq
@[simp] theorem monomial_zero (n : ℤ) : monomial A 0 n = 0 :=
  (monomial_eq_iff A _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩
theorem monomial_mul (a b : A) (n m : ℤ) :
    monomial A a n * monomial A b m = monomial A (a*b) (n+m) := rfl
@[simp] theorem monomial_one : monomial A 1 0 = 1 := rfl
theorem exists_monomial (x : Carrier A) : ∃ a n, x = monomial A a n := by
  exact Con.induction_on x (fun p => ⟨p.1,p.2.toAdd,rfl⟩)
instance : CommMonoidWithZero (Carrier A) where
  zero_mul x := by
    obtain ⟨a,n,rfl⟩ := exists_monomial A x
    change monomial A 0 0 * monomial A a n = 0
    rw [monomial_mul, zero_mul, monomial_zero]
  mul_zero x := by
    obtain ⟨a,n,rfl⟩ := exists_monomial A x
    change monomial A a n * monomial A 0 0 = 0
    rw [monomial_mul, mul_zero, monomial_zero]
def coeff (n : ℤ) (x : Carrier A) : A :=
  Con.liftOn x (fun p => if p.2.toAdd = n then p.1 else 0) (by
    rintro a b ⟨h,k⟩
    rcases k with z | e
    · simp [z, ← h]
    · simp [h,e])
@[simp] theorem coeff_monomial (n m : ℤ) (a : A) :
    coeff A n (monomial A a m) = if m = n then a else 0 := rfl
@[simp] theorem coeff_zero (n : ℤ) : coeff A n 0 = 0 := by
  change coeff A n (monomial A 0 0) = 0
  rw [coeff_monomial]; split <;> rfl
@[ext] theorem ext {x y : Carrier A} (h : ∀ n, coeff A n x = coeff A n y) : x = y := by
  obtain ⟨a,n,rfl⟩ := exists_monomial A x
  obtain ⟨b,m,rfl⟩ := exists_monomial A y
  by_cases hn : n = m
  · subst m
    exact (monomial_eq_iff A _ _ _ _).mpr ⟨by simpa using h n, Or.inr rfl⟩
  · have ha : a = 0 := by simpa [hn, Ne.symm hn] using h n
    have hb : b = 0 := by simpa [hn, Ne.symm hn] using (h m).symm
    simp [ha,hb]
theorem coeff_mul_monomial (n m : ℤ) (a : A) (x : Carrier A) :
    coeff A n (monomial A a m * x) = a * coeff A (n-m) x := by
  obtain ⟨b,k,rfl⟩ := exists_monomial A x
  rw [monomial_mul, coeff_monomial, coeff_monomial]
  by_cases h : m+k = n
  · have h' : k = n-m := by omega
    simp [h']
  · have h' : k ≠ n-m := by omega
    simp [h,h']
variable [NullRelation A] [Band A]
instance : NullRelation (Carrier A) := ⟨fun s => ∀ n : ℤ, IsNull (s.map (coeff A n))⟩
omit [Band A] in
theorem null_iff (s : Multiset (Carrier A)) : IsNull s ↔ ∀ n, IsNull (s.map (coeff A n)) := Iff.rfl
theorem null_monomial {s : Multiset A} (hs : IsNull s) (n : ℤ) :
    IsNull (s.map (fun a => monomial A a n)) := by
  intro m
  by_cases h : n = m
  · simpa [Multiset.map_map, Function.comp_def, h] using hs
  · simp [Multiset.map_map, h]
theorem null_pair (a : A) (n : ℤ) :
    IsNull (monomial A a n ::ₘ monomial A (Band.negative a) n ::ₘ 0) := by
  exact null_monomial A (Band.null_pair a) n
instance : Band (Carrier A) where
  empty := by intro n; exact Coefficients.null_empty
  zero_cons s := by simp only [null_iff, Multiset.map_cons, coeff_zero, Coefficients.null_zero_cons]
  add hs ht := by intro n; simpa only [Multiset.map_add] using Band.add (hs n) (ht n)
  scale x s hs := by
    obtain ⟨a,m,rfl⟩ := exists_monomial A x
    intro n
    simpa only [Multiset.map_map, Function.comp_def, coeff_mul_monomial] using Band.scale a (hs (n-m))
  unique_partner x := by
    obtain ⟨a,n,rfl⟩ := exists_monomial A x
    refine ⟨monomial A (Band.negative a) n, null_pair A a n, ?_⟩
    intro y hy
    apply ext
    intro m
    have hh := Band.eq_negative (hy m)
    rw [hh, coeff_monomial, coeff_monomial]
    split <;> simp_all
variable {A}
variable {B : Type v} [CommMonoidWithZero B] [NullRelation B] [Band B]
/-- Evaluate the coefficient and the invertible Laurent variable independently. -/
def evaluateMonoid (f : Hom A B) (u : Bˣ) : Carrier A →*₀ B where
  toFun x := Con.liftOn x (fun p => f p.1 * ↑(u ^ p.2.toAdd)) (by
    rintro a b ⟨h,k⟩
    rcases k with z | e
    · simp [z, ← h]
    · simp [h,e])
  map_zero' := by change f 0 * ↑(u ^ (0 : ℤ)) = 0; simp
  map_one' := by change f 1 * ↑(u ^ (0 : ℤ)) = 1; simp
  map_mul' x y := by
    obtain ⟨a,n,rfl⟩ := exists_monomial A x
    obtain ⟨b,m,rfl⟩ := exists_monomial A y
    change f (a*b) * ↑(u ^ (n+m)) = (f a * ↑(u ^ n)) * (f b * ↑(u ^ m))
    rw [f.map_mul, zpow_add, Units.val_mul]
    ac_rfl
omit [Band A] [Band B] in
@[simp] theorem evaluateMonoid_monomial (f : Hom A B) (u : Bˣ) (a : A) (n : ℤ) :
    evaluateMonoid f u (monomial A a n) = f a * ↑(u ^ n) := rfl

omit [Band A] in
theorem evaluate_null (f : Hom A B) (u : Bˣ) {s : Multiset (Carrier A)} (hs : IsNull s) :
    IsNull (s.map (evaluateMonoid f u)) := by
  obtain ⟨t,rfl⟩ := Multiset.map_surjective_of_surjective
    (f := fun p : A × ℤ => monomial A p.1 p.2)
    (fun x => by obtain ⟨a,n,h⟩ := exists_monomial A x; exact ⟨(a,n),h.symm⟩) s
  rw [Multiset.map_map]
  apply null_of_fibers Prod.snd (fun p : A × ℤ => evaluateMonoid f u (monomial A p.1 p.2)) t
  intro n
  apply (null_map_ite_iff (fun p : A × ℤ => p.2 = n) _ t).mp
  have hn := Band.scale (↑(u ^ n) : B) (f.map_null (hs n))
  simp only [Multiset.map_map, Function.comp_def, coeff_monomial] at hn
  convert hn using 1
  apply Multiset.map_congr rfl
  intro p _
  dsimp
  by_cases h : p.2 = n
  · simp [h, mul_comm]
  · simp [h]

def evaluate (f : Hom A B) (u : Bˣ) : Hom (Carrier A) B where
  __ := evaluateMonoid f u
  map_null h := evaluate_null f u h
omit [Band A] in
@[simp] theorem evaluate_monomial (f : Hom A B) (u : Bˣ) (a : A) (n : ℤ) :
    evaluate f u (monomial A a n) = f a * ↑(u ^ n) := rfl

/-- Constant coefficients form a null-preserving copy of the original band. -/
def constant : Hom A (Carrier A) where
  toFun a := monomial A a 0
  map_zero' := monomial_zero A 0
  map_one' := monomial_one A
  map_mul' a b := (monomial_mul A a b 0 0).symm
  map_null h := null_monomial A h 0
@[simp] theorem constant_apply (a : A) : constant a = monomial A a 0 := rfl

def variableUnit : (Carrier A)ˣ where
  val := monomial A 1 1
  inv := monomial A 1 (-1)
  val_inv := by rw [monomial_mul]; simp
  inv_val := by rw [monomial_mul]; simp

@[simp] theorem constant_injective : Function.Injective (constant (A := A)) := by
  intro a b h
  exact ((monomial_eq_iff A a b 0 0).mp h).1
@[simp] theorem evaluate_constant (f : Hom A B) (u : Bˣ) (a : A) :
    evaluate f u (constant a) = f a := by simp
omit [Band A] in
@[simp] theorem evaluate_variable (f : Hom A B) (u : Bˣ) :
    evaluate f u (variableUnit (A := A)) = u := by
  change evaluate f u (monomial A 1 1) = u
  simp

private def unitMonomial : Multiplicative ℤ →* (Carrier A)ˣ where
  toFun n := ⟨monomial A 1 n.toAdd, monomial A 1 (-n.toAdd), by
    rw [monomial_mul]; simp, by rw [monomial_mul]; simp⟩
  map_one' := by apply Units.ext; exact monomial_one A
  map_mul' n m := by
    apply Units.ext
    change monomial A 1 (n.toAdd + m.toAdd) = monomial A 1 n.toAdd * monomial A 1 m.toAdd
    rw [monomial_mul, one_mul]

omit [NullRelation A] [Band A] in
theorem variableUnit_zpow (n : ℤ) :
    ↑(variableUnit (A := A) ^ n) = monomial A 1 n := by
  have h := (unitMonomial (A := A)).map_zpow (Multiplicative.ofAdd 1) n
  have he : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
    simp
  rw [he] at h
  exact congrArg Units.val h.symm

theorem monomial_factor (a : A) (n : ℤ) :
    monomial A a n = constant a * ↑(variableUnit (A := A) ^ n) := by
  rw [variableUnit_zpow, constant_apply, monomial_mul]
  simp

omit [Band B] in
/-- Values on coefficients and the Laurent unit determine every morphism. -/
@[ext] theorem hom_ext {f g : Hom (Carrier A) B}
    (hc : ∀ a, f (constant a) = g (constant a))
    (ht : f (variableUnit (A := A)) = g (variableUnit (A := A))) : f = g := by
  have hu : Units.map f.toMonoidWithZeroHom.toMonoidHom variableUnit =
      Units.map g.toMonoidWithZeroHom.toMonoidHom variableUnit := Units.ext ht
  ext x
  obtain ⟨a,n,rfl⟩ := exists_monomial A x
  rw [monomial_factor, f.map_mul, g.map_mul, hc]
  congr 1
  have hh := congrArg Units.val (congrArg (fun u : Bˣ => u ^ n) hu)
  rw [← map_zpow, ← map_zpow] at hh
  exact hh

/-- The scale is an independent unit; no coefficient is required to be nonzero. -/
def homEquiv : Hom (Carrier A) B ≃ Hom A B × Bˣ where
  toFun f := (f.comp constant, Units.map f.toMonoidWithZeroHom.toMonoidHom variableUnit)
  invFun p := evaluate p.1 p.2
  left_inv f := by
    apply hom_ext
    · intro a; exact evaluate_constant _ _ a
    · exact evaluate_variable _ _
  right_inv p := by
    apply Prod.ext
    · ext a; exact evaluate_constant _ _ a
    · apply Units.ext; exact evaluate_variable _ _

variable {D : Type*} [CommMonoidWithZero D] [NullRelation D] [Band D]
theorem homEquiv_natural (f : Hom (Carrier A) B) (g : Hom B D) :
    homEquiv (g.comp f) =
      (g.comp (homEquiv f).1, Units.map g.toMonoidWithZeroHom.toMonoidHom (homEquiv f).2) := rfl

@[simp] theorem coeff_constant (a : A) (n : ℤ) :
    coeff A n (constant a) = if n = 0 then a else 0 := by
  simp only [constant_apply, coeff_monomial, eq_comm]

/-- A homogeneous null sum reflects precisely the original coefficient nullity. -/
theorem null_monomial_iff (s : Multiset A) (n : ℤ) :
    IsNull (s.map (fun a => monomial A a n)) ↔ IsNull s := by
  constructor
  · intro h
    simpa only [Multiset.map_map, Function.comp_def, coeff_monomial, ite_true,
      Multiset.map_id'] using h n
  · exact fun h => null_monomial A h n

theorem negative_monomial (a : A) (n : ℤ) :
    Band.negative (monomial A a n) = monomial A (Band.negative a) n :=
  (Band.eq_negative (null_pair A a n)).symm

/-- The Laurent carrier remains trivial when the coefficient band is trivial. -/
instance [Subsingleton A] : Subsingleton (Carrier A) where
  allEq x y := by
    obtain ⟨a,n,rfl⟩ := exists_monomial A x
    obtain ⟨b,m,rfl⟩ := exists_monomial A y
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, monomial_zero, monomial_zero]

/-- Change coefficients while preserving the Laurent exponent. -/
def map (f : Hom A B) : Hom (Carrier A) (Carrier B) :=
  evaluate (constant.comp f) variableUnit
omit [Band A] in
@[simp] theorem map_monomial (f : Hom A B) (a : A) (n : ℤ) :
    map f (monomial A a n) = monomial B (f a) n := by
  rw [map, evaluate_monomial, Hom.comp_apply, ← monomial_factor]

omit [Band A] in
theorem map_comp (f : Hom A B) (g : Hom B D) : map (g.comp f) = (map g).comp (map f) := by
  apply Hom.ext
  intro x
  obtain ⟨a,n,rfl⟩ := exists_monomial A x
  simp

end Applications.Matroid.Coefficients.LaurentBand

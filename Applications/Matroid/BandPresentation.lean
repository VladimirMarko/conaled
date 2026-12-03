import Applications.Matroid.Coefficients
import Mathlib.GroupTheory.Congruence.Hom

/-! # Band quotients by generated null relations

Null ideals use substitution, not fusion. Their binary relations induce an
actual multiplicative quotient, so imposing relations may identify coefficients.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients
open Band
universe u v
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Null-preserving multiplicative maps preserve the derived negative. -/
theorem Hom.map_bandNegative {C : Type v} [CommMonoidWithZero C] [NullRelation C]
    [Band C] (f : Hom B C) (a : B) : f (negative a) = negative (f a) := by
  apply eq_negative
  simpa using f.map_null (null_pair a)

/-- A null ideal contains the original null sums and is closed under
substitution of equal coefficients. No fusion axiom is imposed. -/
structure NullIdeal (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] where
  holds : Multiset B → Prop
  contains {s} : IsNull s → holds s
  add {s t} : holds s → holds t → holds (s + t)
  scale (a : B) {s} : holds s → holds (s.map (a * ·))
  zero_cons (s) : holds (0 ::ₘ s) ↔ holds s
  substitute {a b : B} {s : Multiset B} :
    holds (a ::ₘ negative b ::ₘ 0) → holds (b ::ₘ s) → holds (a ::ₘ s)

namespace NullIdeal
variable (I : NullIdeal B)

def rel (a b : B) : Prop := I.holds (a ::ₘ negative b ::ₘ 0)

theorem rel_refl (a : B) : I.rel a a := I.contains (null_pair a)

theorem rel_symm {a b : B} (h : I.rel a b) : I.rel b a := by
  have hn (x : B) : negative 1 * x = negative x := by
    rw [negative_eq_mul x, mul_comm]
  have hs := I.scale (negative 1) h
  simp only [Multiset.map_cons, Multiset.map_zero, hn, negative_negative] at hs
  simpa only [rel, Multiset.cons_swap] using hs

theorem rel_trans {a b c : B} (h : I.rel a b) (k : I.rel b c) : I.rel a c :=
  I.substitute h k

theorem rel_mul_left (c : B) {a b : B} (h : I.rel a b) : I.rel (c*a) (c*b) := by
  have hn : c * negative b = negative (c*b) := by
    rw [negative_eq_mul b, negative_eq_mul (c*b), mul_assoc]
  simpa only [rel, Multiset.map_cons, Multiset.map_zero, hn] using I.scale c h

/-- Binary null relations form the carrier congruence. -/
def congruence : Con B where
  r := I.rel
  iseqv := ⟨I.rel_refl, I.rel_symm, I.rel_trans⟩
  mul' {a b c d} h k := by
    exact I.rel_trans (by simpa only [mul_comm] using I.rel_mul_left c h)
      (I.rel_mul_left b k)

/-- Replacing any finite collection of congruent summands preserves nullity. -/
theorem replace {s t : Multiset B} (h : Multiset.Rel I.rel s t) (z : Multiset B) :
    I.holds (s+z) ↔ I.holds (t+z) := by
  induction h generalizing z with
  | zero => rfl
  | @cons a b s t hab hst ih =>
    rw [Multiset.cons_add, Multiset.cons_add]
    constructor
    · intro hs
      have hb := I.substitute (I.rel_symm hab) hs
      have := (ih (b ::ₘ z)).mp (by simpa only [Multiset.add_cons] using hb)
      simpa only [Multiset.add_cons] using this
    · intro ht
      have ha := I.substitute hab ht
      have := (ih (a ::ₘ z)).mpr (by simpa only [Multiset.add_cons] using ha)
      simpa only [Multiset.add_cons] using this

/-- The quotient carrier can identify monomials forced equal by relations. -/
def Quotient := I.congruence.Quotient
instance : CommMonoid I.Quotient := inferInstanceAs (CommMonoid I.congruence.Quotient)
instance : Zero I.Quotient := ⟨I.congruence.toQuotient 0⟩
instance : CommMonoidWithZero I.Quotient where
  __ := (inferInstance : CommMonoid I.Quotient)
  zero := I.congruence.toQuotient 0
  zero_mul x := by
    induction x using _root_.Quotient.inductionOn with
    | h a => exact congrArg I.congruence.toQuotient (zero_mul a)
  mul_zero x := by
    induction x using _root_.Quotient.inductionOn with
    | h a => exact congrArg I.congruence.toQuotient (mul_zero a)

/-- The multiplicative quotient map. -/
def quotientMap : B →*₀ I.Quotient where
  __ := I.congruence.mk'
  map_zero' := rfl

theorem quotientMap_eq_iff (a b : B) : I.quotientMap a = I.quotientMap b ↔ I.rel a b := _root_.Quotient.eq

theorem quotientMap_surjective : Function.Surjective I.quotientMap := _root_.Quotient.mk_surjective

theorem holds_of_map_eq {s t : Multiset B} (h : s.map I.quotientMap = t.map I.quotientMap) :
    I.holds s ↔ I.holds t := by
  have hr : Multiset.Rel I.rel s t := by
    have hh := (Multiset.rel_eq).mpr h
    rw [Multiset.rel_map] at hh
    exact hh.mono (fun a _ b _ hab => (I.quotientMap_eq_iff a b).mp hab)
  simpa using I.replace hr 0

instance : NullRelation I.Quotient :=
  ⟨fun s => ∃ t : Multiset B, t.map I.quotientMap = s ∧ I.holds t⟩

theorem null_map_iff (s : Multiset B) : IsNull (s.map I.quotientMap) ↔ I.holds s := by
  constructor
  · rintro ⟨t,ht,hnull⟩
    exact (I.holds_of_map_eq ht).mp hnull
  · exact fun h => ⟨s,rfl,h⟩

instance : Band I.Quotient where
  empty := ⟨0,rfl,I.contains null_empty⟩
  zero_cons s := by
    obtain ⟨t,rfl⟩ := Multiset.map_surjective_of_surjective I.quotientMap_surjective s
    simpa only [← I.quotientMap.map_zero, ← Multiset.map_cons, null_map_iff] using I.zero_cons t
  add := by
    rintro s t ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,Multiset.map_add _ _ _,I.add ha hb⟩
  scale := by
    rintro a s ⟨t,rfl,ht⟩
    obtain ⟨b,rfl⟩ := I.quotientMap_surjective a
    refine ⟨t.map (b * ·),?_,I.scale b ht⟩
    simp only [Multiset.map_map, Function.comp_def, map_mul]
  unique_partner a := by
    obtain ⟨b,rfl⟩ := I.quotientMap_surjective a
    refine ⟨I.quotientMap (negative b), ?_, ?_⟩
    · exact (I.null_map_iff (b ::ₘ negative b ::ₘ 0)).mpr (I.rel_refl b)
    · intro c hc
      obtain ⟨d,rfl⟩ := I.quotientMap_surjective c
      apply (I.quotientMap_eq_iff d (negative b)).mpr
      have hd : I.holds (b ::ₘ d ::ₘ 0) := (I.null_map_iff _).mp hc
      simpa only [rel, negative_negative, Multiset.cons_swap] using hd

/-- The quotient map preserves the original null structure. -/
def projection : Hom B I.Quotient where
  __ := I.quotientMap
  map_null h := (I.null_map_iff _).mpr (I.contains h)

/-- A null ideal generated by a family of specified finite relations. -/
def generated (R : Multiset B → Prop) : NullIdeal B where
  holds s := ∀ I : NullIdeal B, (∀ t, R t → I.holds t) → I.holds s
  contains h I _ := I.contains h
  add hs ht I hI := I.add (hs I hI) (ht I hI)
  scale a {_s} hs I hI := I.scale a (hs I hI)
  zero_cons s := ⟨fun h I hI => (I.zero_cons s).mp (h I hI),
    fun h I hI => (I.zero_cons s).mpr (h I hI)⟩
  substitute hab hs I hI := I.substitute (hab I hI) (hs I hI)

theorem generated_contains {R : Multiset B → Prop} {s : Multiset B} (h : R s) :
    (generated R).holds s := fun _ hI => hI _ h

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

/-- The inverse image of nullity satisfies substitution by uniqueness of partners. -/
def kernel (f : Hom B C) : NullIdeal B where
  holds s := IsNull (s.map f)
  contains h := f.map_null h
  add hs ht := by simpa only [Multiset.map_add] using Band.add hs ht
  scale a {s} hs := by
    simpa only [Multiset.map_map, Function.comp_def, map_mul] using Band.scale (f a) hs
  zero_cons s := by simp only [Multiset.map_cons, f.map_zero, null_zero_cons]
  substitute {a b} {s} hab hs := by
    have he : f a = f b := by
      have hn : negative (f b) = negative (f a) := eq_negative (by
        simpa only [Multiset.map_cons, Multiset.map_zero, f.map_bandNegative] using hab)
      simpa only [negative_negative] using congrArg negative hn.symm
    simpa only [Multiset.map_cons, he] using hs

/-- Null-ideal containment is exactly the hypothesis needed for factorization. -/
def lift (f : Hom B C) (hf : ∀ s, I.holds s → IsNull (s.map f)) : Hom I.Quotient C where
  toMonoidWithZeroHom :=
    { __ := I.congruence.lift f.toMonoidWithZeroHom.toMonoidHom (by
        intro a b hab
        change f a = f b
        have hn : negative (f b) = negative (f a) := eq_negative (by
          simpa only [Multiset.map_cons, Multiset.map_zero, f.map_bandNegative] using hf _ hab)
        simpa only [negative_negative] using congrArg negative hn.symm)
      map_zero' := f.map_zero }
  map_null := by
    rintro s ⟨t,rfl,ht⟩
    rw [Multiset.map_map]
    exact hf t ht

@[simp] theorem lift_quotientMap (f : Hom B C) (hf) (a : B) : I.lift f hf (I.quotientMap a) = f a := rfl

omit [Band C] in
@[ext] theorem hom_ext {f g : Hom I.Quotient C}
    (h : ∀ a, f (I.quotientMap a) = g (I.quotientMap a)) : f = g := by
  ext q
  obtain ⟨a,rfl⟩ := I.quotientMap_surjective q
  exact h a

/-- Maps from a generated quotient correspond to maps satisfying its stated relations. -/
def homEquiv (R : Multiset B → Prop) :
    Hom (generated R).Quotient C ≃ {f : Hom B C // ∀ s, R s → IsNull (s.map f)} where
  toFun f := ⟨f.comp (generated R).projection, fun s hs => by
    have := f.map_null ((generated R).null_map_iff s |>.mpr (generated_contains hs))
    rw [Multiset.map_map] at this
    exact this⟩
  invFun f := (generated R).lift f.val (fun s hs => hs (kernel f.val) f.property)
  left_inv f := by apply hom_ext; intro a; rfl
  right_inv f := by apply Subtype.ext; ext a; rfl

end NullIdeal
end Applications.Matroid.Coefficients

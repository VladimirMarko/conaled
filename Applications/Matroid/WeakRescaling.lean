import Applications.Matroid.ShortRetract
import Applications.Matroid.UniversalComparison
import Applications.Matroid.RescalingClasses

/-! # Weak rescaling classes via the enlarged target -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

namespace Coefficients.LongNull
variable {F G E : Type*} [CommGroupWithZero F] [NullRelation F] [Band F]
  [CommGroupWithZero G] [NullRelation G] [Band G] {r : ℕ}

/-- A map preserving short sums preserves every enlarged relation. -/
def push (f : F →*₀ G) (hf : ShortNull.Preserves f) : Hom (LongNull F) (LongNull G) where
  toMonoidWithZeroHom := f
  map_null := by
    intro s hs
    change enlarged (F := F) s at hs
    change enlarged (Multiset.map f s)
    by_cases hn : nonzeroCount (F := F) s ≤ 3
    · exact Or.inl (hf _ (hs.resolve_right (not_lt.mpr hn)) hn)
    exact Or.inr ((lt_of_not_ge hn).trans_eq (nonzeroCount_map f (fun _ ↦ map_eq_zero f) _).symm)

variable [Tract F] [Tract G]

/-- Applying the inclusion neither adds nor loses weak projective points.
Recover the inverse through the short-generated structures on both sides. -/
def weakEquiv : WeakCoefficientMatroid F E r ≃ WeakCoefficientMatroid (LongNull F) E r where
  toFun := WeakCoefficientMatroid.map (inclusion F)
  invFun P := WeakCoefficientMatroid.map (transfer.symm (Hom.id (LongNull F)))
    (ShortNull.weakEquiv.symm P)
  left_inv P := by
    obtain ⟨Q,rfl⟩ := ShortNull.weakEquiv.surjective P
    have h : WeakCoefficientMatroid.map (inclusion F) (ShortNull.weakEquiv Q) =
        ShortNull.weakEquiv (WeakCoefficientMatroid.map (ShortNull.map (inclusion F)) Q) := by
      change WeakCoefficientMatroid.map _ (WeakCoefficientMatroid.map (ShortNull.forget _) Q) =
        WeakCoefficientMatroid.map (ShortNull.forget _) _
      rw [← WeakCoefficientMatroid.map_comp,← WeakCoefficientMatroid.map_comp,
        ShortNull.forget_map]
    dsimp only
    rw [h,Equiv.symm_apply_apply,← WeakCoefficientMatroid.map_comp]
    rfl
  right_inv P := by
    rw [← WeakCoefficientMatroid.map_comp]
    exact ShortNull.weakEquiv.apply_symm_apply P

theorem push_weak (f : F →*₀ G) (hf : ShortNull.Preserves f) (P : WeakCoefficientMatroid F E r) :
    WeakCoefficientMatroid.map (push f hf) (weakEquiv P) =
      weakEquiv (ShortNull.weakMap f hf P) := by
  obtain ⟨Q,rfl⟩ := ShortNull.weakEquiv.surjective P
  unfold ShortNull.weakMap
  rw [Equiv.symm_apply_apply]
  change WeakCoefficientMatroid.map _ (WeakCoefficientMatroid.map (inclusion F)
    (WeakCoefficientMatroid.map (ShortNull.forget F) Q)) =
    WeakCoefficientMatroid.map (inclusion G) _
  rw [← WeakCoefficientMatroid.map_comp,← WeakCoefficientMatroid.map_comp,
    ← WeakCoefficientMatroid.map_comp]
  rfl

variable [Finite E]

/-- All the weak coordinates become strong in the enlarged target. -/
def strongEquiv : WeakCoefficientMatroid F E r ≃ StrongCoefficientMatroid (LongNull F) E r :=
  weakEquiv.trans
    (Equiv.ofBijective StrongCoefficientMatroid.toWeak
      ⟨StrongCoefficientMatroid.toWeak_injective,long⟩).symm

theorem toWeak (P : WeakCoefficientMatroid F E r) :
    (strongEquiv P).toWeak = weakEquiv P :=
  (Equiv.ofBijective StrongCoefficientMatroid.toWeak
    ⟨StrongCoefficientMatroid.toWeak_injective,long⟩).apply_symm_apply _

theorem native (P : WeakCoefficientMatroid F E r) : (strongEquiv P).native = P.native := by
  rw [← StrongCoefficientMatroid.native_toWeak,toWeak]
  exact WeakCoefficientMatroid.native_map _ _

theorem smul (P : WeakCoefficientMatroid F E r) (t : E → Fˣ) :
    strongEquiv (t • P) = (show E → (LongNull F)ˣ from t) • strongEquiv P := by
  apply StrongCoefficientMatroid.toWeak_injective
  rw [StrongCoefficientMatroid.toWeak_smul,toWeak,toWeak]
  exact WeakCoefficientMatroid.map_smul t P (inclusion F)

end Coefficients.LongNull

/-- Reuse the strong orbit quotient after change of target. The exact
orbit criterion and coverage below identify its classes on weak points. -/
abbrev WeakRescalingClasses {E : Type*} [Finite E] (M : _root_.Matroid E) (r : ℕ)
    (F : Type*) [CommGroupWithZero F] [NullRelation F] [Band F] :=
  RescalingClasses M r (LongNull F)

namespace WeakRescalingClasses
variable {F G H E : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]
  [CommGroupWithZero H] [NullRelation H] [Band H]

def ofRep (P : WeakCoefficientMatroid F E r) (hp : P.native = M) : WeakRescalingClasses M r F :=
  RescalingClasses.ofRep (LongNull.strongEquiv P) ((LongNull.native P).trans hp)

theorem eq_iff {P Q : WeakCoefficientMatroid F E r} {hp : P.native = M} {hq : Q.native = M} :
    ofRep P hp = ofRep Q hq ↔ ∃ t : E → Fˣ, t • Q = P := by
  rw [ofRep,ofRep,RescalingClasses.eq_iff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,LongNull.strongEquiv.injective ((LongNull.smul Q t).trans h)⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,(LongNull.smul Q t).symm⟩

theorem exists_rep (a : WeakRescalingClasses M r F) :
    ∃ (P : WeakCoefficientMatroid F E r) (hp : P.native = M), ofRep P hp = a := by
  induction a using Quotient.inductionOn with
  | _ q =>
    obtain ⟨P,hP⟩ := LongNull.strongEquiv.surjective q.val
    refine ⟨P,(LongNull.native P).symm.trans ((congrArg StrongCoefficientMatroid.native hP).trans
      q.property),RescalingClasses.eq_iff.mpr ⟨1,?_⟩⟩
    rw [one_smul,hP]

def push (f : F →*₀ G) (hf : ShortNull.Preserves f) :
    WeakRescalingClasses M r F → WeakRescalingClasses M r G :=
  RescalingClasses.map (LongNull.push f hf)

def map (f : Hom F G) : WeakRescalingClasses M r F → WeakRescalingClasses M r G :=
  push f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h)

omit [Tract F] [Tract G] in
theorem push_comp (f : F →*₀ G) (hf : ShortNull.Preserves f)
    (g : G →*₀ H) (hg : ShortNull.Preserves g) (a : WeakRescalingClasses M r F) :
    push (g.comp f) (hg.comp hf) a = push g hg (push f hf a) :=
  RescalingClasses.map_comp (LongNull.push f hf) (LongNull.push g hg) a

theorem push_ofRep (f : F →*₀ G) (hf : ShortNull.Preserves f)
    (P : WeakCoefficientMatroid F E r) (hp : P.native = M) :
    push f hf (ofRep P hp) = ofRep (ShortNull.weakMap f hf P)
      ((ShortNull.native_weakMap f hf P).trans hp) := by
  rw [push,ofRep,RescalingClasses.map_ofRep,ofRep,RescalingClasses.eq_iff]
  refine ⟨1,?_⟩
  rw [one_smul]
  apply StrongCoefficientMatroid.toWeak_injective
  rw [StrongCoefficientMatroid.toWeak_map,LongNull.toWeak,LongNull.toWeak,LongNull.push_weak]

theorem map_ofRep (f : Hom F G) (P : WeakCoefficientMatroid F E r) (hp : P.native = M) :
    map f (ofRep P hp) = ofRep (WeakCoefficientMatroid.map f P)
      ((WeakCoefficientMatroid.native_map f P).trans hp) := by
  exact (push_ofRep f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h) P hp).trans
    (eq_iff.mpr ⟨1,(one_smul _ _).trans (ShortNull.weakMap_hom f P).symm⟩)

omit [Tract F] in
@[simp] theorem map_id (a : WeakRescalingClasses M r F) : map (Hom.id F) a = a :=
  RescalingClasses.map_id a

omit [Tract F] [Tract G] in
theorem map_comp (f : Hom F G) (g : Hom G H) (a : WeakRescalingClasses M r F) :
    map (g.comp f) a = map g (map f a) :=
  RescalingClasses.map_comp (LongNull.push f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h))
    (LongNull.push g.toMonoidWithZeroHom (fun _ h _ ↦ g.map_null h)) a

end WeakRescalingClasses
end Applications.Matroid

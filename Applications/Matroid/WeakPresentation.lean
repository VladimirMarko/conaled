import Applications.Matroid.OrderedOverlaps

/-! # A normalized three-term presentation with specified invertible coordinates -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

namespace Coefficients.FreeBand
variable {I B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  (R : Multiset (Carrier I) → Prop) (U : Set I)

/-- Localize the presented band at a family of generators. -/
def denominators : Submonoid (Presented R) :=
  Submonoid.closure ((fun i ↦ (NullIdeal.generated R).quotientMap (generator I i)) '' U)

abbrev Localized := BandLocalization.Carrier (denominators R U)

def sectionOf (i : I) : Localized R U :=
  BandLocalization.of _ ((NullIdeal.generated R).quotientMap (generator I i))

omit [Band B] in
private theorem units (f : Hom (Presented R) B) :
    (∀ d : denominators R U, IsUnit (f d)) ↔
      ∀ i ∈ U, IsUnit (f ((NullIdeal.generated R).quotientMap (generator I i))) := by
  constructor
  · exact fun h i hi ↦ h ⟨_,Submonoid.subset_closure ⟨i,hi,rfl⟩⟩
  intro h d
  refine Submonoid.closure_induction (motive := fun x _ ↦ IsUnit (f x)) ?_ ?_ ?_ d.property
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  · rw [map_one]; exact isUnit_one
  · intro a b _ _ ha hb
    rw [map_mul]
    exact ha.mul hb

/-- The values on U are units. No inverses need to be chosen by the caller. -/
def localizedEquiv :
    Hom (Localized R U) B ≃ {q : I → B // Satisfies R q ∧ ∀ i ∈ U, IsUnit (q i)} :=
  (BandLocalization.homEquiv _).trans
    ((Equiv.subtypeEquiv (presentedHomEquiv R)
      (p := fun f ↦ ∀ s : denominators R U, IsUnit (f s))
      (q := fun q ↦ ∀ i ∈ U, IsUnit (q.val i)) (units R U)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (Satisfies R) (fun q : I → B ↦ ∀ i ∈ U, IsUnit (q i))))

/-- Equivalently specify units themselves with their underlying values. -/
def explicitUnits :
    Hom (Localized R U) B ≃
      {p : (I → B) × (U → Bˣ) // Satisfies R p.1 ∧ ∀ i : U, ↑(p.2 i) = p.1 i} :=
  (localizedEquiv R U).trans
    { toFun := fun q ↦ ⟨(q.val,fun i ↦ (q.property.2 i i.property).unit),q.property.1,fun _ ↦ rfl⟩
      invFun := fun p ↦ ⟨p.val.1,p.property.1,fun i hi ↦ ⟨p.val.2 ⟨i,hi⟩,p.property.2 _⟩⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext rfl (funext fun i ↦ Units.ext (p.property.2 i).symm)) }

end Coefficients.FreeBand

namespace PluckerBand.WeakRealization
open Coefficients.Band
variable {E B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {r : ℕ} (j : Fin r → E) (U : Set (Fin r → E))

/-- The same indexing convention as PluckerCoordinates.ThreeTerm. -/
def ternary : {r : ℕ} → ((Fin r → E) → B) → Multiset B → Prop
  | 0, _, _ => False
  | _+1, q, s => ∃ x y, (Set.range x \ Set.range y).ncard = 3 ∧
      s = Finset.univ.val.map (terms q x y)

def relations (s : Multiset (FreeBand.Carrier (Fin r → E))) : Prop :=
  let g := FreeBand.generator (Fin r → E)
  (∃ x, x ∉ U ∧ s = g x ::ₘ 0) ∨
  s = g j ::ₘ negative 1 ::ₘ 0 ∨
  (∃ x i k, i ≠ k ∧ x i = x k ∧ s = g x ::ₘ 0) ∨
  (∃ x i k, i ≠ k ∧ s = g x ::ₘ g (x ∘ Equiv.swap i k) ::ₘ 0) ∨
  ternary g s

abbrev Algebra := FreeBand.Localized (relations j U) U
abbrev coordinate := FreeBand.sectionOf (relations j U) U

abbrev Data (B : Type*) [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {q : (Fin r → E) → B // FreeBand.Satisfies (relations j U) q ∧ ∀ i ∈ U, IsUnit (q i)}

def homEquiv : Hom (Algebra j U) B ≃ Data j U B :=
  FreeBand.localizedEquiv (relations j U) U

theorem homEquiv_apply (f : Hom (Algebra j U) B) (i : Fin r → E) :
    (homEquiv j U f).val i = f (coordinate j U i) := rfl

theorem satisfies_iff (q : (Fin r → E) → B) :
    FreeBand.Satisfies (relations j U) q ↔
      (∀ x ∉ U, q x = 0) ∧ q j = 1 ∧
      (∀ x i k, i ≠ k → x i = x k → q x = 0) ∧
      (∀ x i k, i ≠ k → q (x ∘ Equiv.swap i k) = negative (q x)) ∧
      ∀ s, ternary q s → IsNull s := by
  have ht : (∀ s, ternary (FreeBand.generator (Fin r → E)) s →
      IsNull (s.map (FreeBand.evaluate q))) ↔ ∀ s, ternary q s → IsNull s := by
    cases r with
    | zero => simp [ternary]
    | succ n =>
      have he : FreeBand.evaluate q ∘ FreeBand.generator (Fin (n+1) → E) = q :=
        funext (FreeBand.evaluate_generator q)
      constructor <;> rintro h _ ⟨x,y,hxy,rfl⟩
      · simpa only [Multiset.map_map,terms_map,he] using h _ ⟨x,y,hxy,rfl⟩
      rw [Multiset.map_map,terms_map,he]
      exact h _ ⟨x,y,hxy,rfl⟩
  rw [← ht]
  have pair (a b : B) : IsNull (a ::ₘ b ::ₘ 0) ↔ b = negative a :=
    ⟨eq_negative,fun h ↦ h.symm ▸ null_pair a⟩
  simp only [FreeBand.Satisfies,relations,or_imp,forall_and,forall_exists_index,and_imp,
    forall_comm (α := Multiset _),forall_eq,Multiset.map_cons,Multiset.map_zero,
    FreeBand.evaluate_generator,Hom.map_bandNegative,Hom.map_one,PluckerCharts.null_difference_iff,
    null_singleton_iff]
  simp only [pair]

end PluckerBand.WeakRealization
end Applications.Matroid

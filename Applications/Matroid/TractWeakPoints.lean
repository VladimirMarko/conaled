import Applications.Matroid.TractNullBounds

/-! # Weak tract points as strong points over the enlarged idyll -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.LongNull
open Set
variable {F G E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ}

theorem tractOfTract : Tract (LongNull F) :=
  let _ : Band (LongNull F) := bandOfTract
  tractOfBand _

attribute [local instance] bandOfTract tractOfTract

/-- Forget the enlargement on the underlying alternating function.
Only the sign law uses a coefficient relation. -/
def original (p : PluckerCoordinates (LongNull F) E r) : PluckerCoordinates F E r where
  toFun := p.toFun
  nonzero := p.nonzero
  repeated := p.repeated
  swap x i j h := (p.swap x i j h).trans
    (congrArg (· * p x) (Hom.map_epsilon (inclusion F)).symm)

theorem weak_iff (p : PluckerCoordinates F E r) : (p.map (inclusion F)).Weak ↔ p.Weak := by
  apply PluckerCoordinates.weak_iff_of_reflects_short
  intro s hs h
  change enlarged (s.map id) at h
  rw [Multiset.map_id] at h
  exact (short_iff s hs).mp h

def weakEquiv :
    WeakCoefficientMatroid F E r ≃ WeakCoefficientMatroid (LongNull F) E r :=
  Equiv.ofBijective (WeakCoefficientMatroid.map (inclusion F)) (by
    constructor
    · intro P Q
      induction P using Quotient.inductionOn with
      | _ p =>
        induction Q using Quotient.inductionOn with
        | _ q =>
          change WeakCoefficientMatroid.mk (p.val.map _) _ =
            WeakCoefficientMatroid.mk (q.val.map _) _ →
            WeakCoefficientMatroid.mk p.val _ = WeakCoefficientMatroid.mk q.val _
          rw [WeakCoefficientMatroid.mk_eq_mk,WeakCoefficientMatroid.mk_eq_mk]
          rintro ⟨a,ha⟩
          exact ⟨a,congrArg original ha⟩
    intro P
    induction P using Quotient.inductionOn with
    | _ p => exact ⟨WeakCoefficientMatroid.mk (original p.val) ((weak_iff _).mp p.property),rfl⟩)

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

end Applications.Matroid.Coefficients.LongNull

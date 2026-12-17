import Applications.Matroid.ShortNull
import Applications.Matroid.LowRankRelations
import Applications.Matroid.IntersectionRelations

/-! # Short null sums suffice for weak projective representations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients Set
variable {E F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ}

/-- For injective long tuples the term count is bounded by the number
of exceptional labels. Repeated tuples are handled by alternation. -/
theorem weak_iff_of_reflects_short (f : Hom F G)
    (hf : ∀ s : Multiset F, nonzeroCount s ≤ 3 → IsNull (s.map f) → IsNull s)
    (p : PluckerCoordinates F E r) : (p.map f).Weak ↔ p.Weak := by
  refine ⟨fun h ↦ ⟨?_,p.bounded_three_iff.mp ?_⟩,fun h ↦ h.map _⟩
  · simpa only [_root_.Matroid.ExchangeProperty,map_isBase] using h.1
  cases r with
  | zero => trivial
  | succ n =>
    apply (p.bounded_iff_injective 3).mpr
    intro x y hx _ hl hu
    have hc : nonzeroCount (Finset.univ.val.map (p.relationTerms x y)) ≤ 3 := by
      rw [p.term_count_eq x y hx]
      exact (ncard_le_ncard (p.termSupport_subset_sdiff x y) (finite_range x).sdiff).trans hu
    apply hf _ hc
    rw [Multiset.map_map,← show (p.map f).relationTerms x y =
      f ∘ p.relationTerms x y from funext (p.relationTerms_map _ x y)]
    exact h.2 x y (le_antisymm hu hl)

end Applications.Matroid.PluckerCoordinates

namespace Applications.Matroid.Coefficients.ShortNull
open PluckerCoordinates Set

variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F] {r : ℕ}

/-- Restriction changes only the null relation. The sign is already
determined by a two-term relation. -/
def restrict (p : PluckerCoordinates F E r) : PluckerCoordinates (ShortNull F) E r where
  toFun := p.toFun
  nonzero := p.nonzero
  repeated := p.repeated
  swap x i j h := by
    have he : forget F Tract.epsilon = Tract.epsilon := Hom.map_epsilon _
    exact (p.swap x i j h).trans (congrArg (· * p x) he.symm)

@[simp] theorem forget_restrict (p : PluckerCoordinates F E r) :
    (restrict p).map (forget F) = p := rfl

theorem weak_iff (p : PluckerCoordinates (ShortNull F) E r) :
    (p.map (forget F)).Weak ↔ p.Weak :=
  weak_iff_of_reflects_short (forget F) (fun s hs ↦ (short_iff s hs).mpr) p

/-- The actual coefficient map induces a bijection on projective classes. -/
def weakEquiv : WeakCoefficientMatroid (ShortNull F) E r ≃ WeakCoefficientMatroid F E r :=
  Equiv.ofBijective (WeakCoefficientMatroid.map (forget F)) (by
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
          exact ⟨a,congrArg restrict ha⟩
    intro P
    induction P using Quotient.inductionOn with
    | _ p => exact ⟨WeakCoefficientMatroid.mk (restrict p.val)
        ((weak_iff _).mp p.property),rfl⟩)

theorem native_weakEquiv [Finite E] (P : WeakCoefficientMatroid (ShortNull F) E r) :
    (weakEquiv P).native = P.native := WeakCoefficientMatroid.native_map _ _

variable {G : Type*} [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

/-- A multiplicative map preserving only short sums acts on weak points. -/
def weakMap (f : F →*₀ G) (hf : Preserves f) (P : WeakCoefficientMatroid F E r) :
    WeakCoefficientMatroid G E r :=
  WeakCoefficientMatroid.map (homEquiv.symm ⟨f,hf⟩) (weakEquiv.symm P)

theorem native_weakMap [Finite E] (f : F →*₀ G) (hf : Preserves f)
    (P : WeakCoefficientMatroid F E r) :
    (weakMap f hf P).native = P.native := by
  rw [weakMap,WeakCoefficientMatroid.native_map,← native_weakEquiv,Equiv.apply_symm_apply]

theorem weakMap_hom (f : Hom F G) (P : WeakCoefficientMatroid F E r) :
    weakMap f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h) P =
      WeakCoefficientMatroid.map f P := by
  obtain ⟨Q,rfl⟩ := weakEquiv.surjective P
  unfold weakMap
  rw [Equiv.symm_apply_apply]
  exact WeakCoefficientMatroid.map_comp f (forget F) Q

end Applications.Matroid.Coefficients.ShortNull

import Applications.Matroid.CodeProjection

/-! # States at a cut of a linear code -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open ColumnReduction Function Set
variable {k E : Type*} [Field k] (C : Submodule k (E → k)) (S : Set E)

/-- Feasible partial words modulo changes supported entirely on their side. -/
abbrev CodeState := puncture C S ⧸ (shortened C S).submoduleOf (puncture C S)

def prefixState : puncture C S →ₗ[k] CodeState C S :=
  ((shortened C S).submoduleOf (puncture C S)).mkQ

def codeState : C →ₗ[k] CodeState C S :=
  (prefixState C S).comp (readCoordinates C S).rangeRestrict

theorem codeState_surjective : Surjective (codeState C S) := by
  intro a
  obtain ⟨x,hx⟩ := a.out.property
  exact ⟨x,(congrArg (prefixState C S) (Subtype.ext hx)).trans (Submodule.Quotient.mk_out a)⟩

theorem prefixState_eq_iff (x y : puncture C S) :
    prefixState C S x = prefixState C S y ↔ x.val - y.val ∈ shortened C S :=
  Submodule.Quotient.eq _

/-- All possible suffixes, including the empty set for an infeasible prefix. -/
def continuations (x : S → k) : Set (↥(Sᶜ) → k) :=
  {y | extendWord S x + extendWord Sᶜ y ∈ C}

theorem split_word (x : E → k) :
    extendWord S (x ∘ Subtype.val) + extendWord Sᶜ (x ∘ Subtype.val) = x := by
  funext i
  rw [Pi.add_apply]
  by_cases hi : i ∈ S
  · rw [extendWord_zero Sᶜ _ (not_not.mpr hi),add_zero]
    exact extendWord_val S _ ⟨i,hi⟩
  rw [extendWord_zero _ _ hi,zero_add]
  exact extendWord_val Sᶜ _ ⟨i,hi⟩

theorem continuations_nonempty (x : S → k) :
    (continuations C S x).Nonempty ↔ x ∈ puncture C S := by
  rw [mem_puncture]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨_,hy,funext fun i ↦ ?_⟩
    simp [extendWord_zero Sᶜ y (not_not.mpr i.property)]
  rintro ⟨w,hw,rfl⟩
  exact ⟨w ∘ Subtype.val,show extendWord S _ + extendWord Sᶜ _ ∈ C by rwa [split_word]⟩

theorem shared_continuation {x y : S → k} {z : ↥(Sᶜ) → k}
    (hx : z ∈ continuations C S x) (hy : z ∈ continuations C S y) :
    x - y ∈ shortened C S := by
  rw [mem_shortened,map_sub]
  simpa only [add_sub_add_right_eq_sub] using C.sub_mem
    (show extendWord S x + extendWord Sᶜ z ∈ C from hx)
    (show extendWord S y + extendWord Sᶜ z ∈ C from hy)

theorem prefixState_eq_iff_continuations (x y : puncture C S) :
    prefixState C S x = prefixState C S y ↔
      continuations C S x.val = continuations C S y.val := by
  rw [prefixState_eq_iff,mem_shortened,map_sub]
  constructor
  · intro h
    ext z
    change extendWord S x.val + extendWord Sᶜ z ∈ C ↔ extendWord S y.val + extendWord Sᶜ z ∈ C
    constructor
    · intro hx
      convert C.sub_mem hx h using 1; abel
    intro hy
    convert C.add_mem h hy using 1; abel
  intro he
  obtain ⟨z,hz⟩ := (continuations_nonempty C S x.val).mpr x.property
  rw [← map_sub,← mem_shortened]
  exact shared_continuation C S hz (he ▸ hz)

theorem disjoint_continuations {x y : puncture C S}
    (h : prefixState C S x ≠ prefixState C S y) :
    Disjoint (continuations C S x.val) (continuations C S y.val) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ h ((prefixState_eq_iff C S x y).mpr
    (shared_continuation C S hx hy))

/-- Join the S-coordinates of x to the complementary coordinates of y. -/
def spliceWord (x y : E → k) : E → k := extendWord S ((x - y) ∘ Subtype.val) + y

theorem spliceWord_of_mem (x y : E → k) {i : E} (hi : i ∈ S) : spliceWord S x y i = x i := by
  unfold spliceWord
  rw [Pi.add_apply,extendWord_val S _ ⟨i,hi⟩]
  exact sub_add_cancel _ _

theorem spliceWord_of_notMem (x y : E → k) {i : E} (hi : i ∉ S) :
    spliceWord S x y i = y i := by
  rw [spliceWord,Pi.add_apply,extendWord_zero _ _ hi,zero_add]

theorem codeState_eq_iff (x y : C) :
    codeState C S x = codeState C S y ↔ spliceWord S x.val y.val ∈ C := by
  change prefixState C S _ = prefixState C S _ ↔ _
  rw [prefixState_eq_iff,mem_shortened,spliceWord]
  change extendWord S ((x.val - y.val) ∘ Subtype.val) ∈ C ↔ _
  exact ⟨fun h ↦ C.add_mem h y.property,fun h ↦ by
    simpa only [add_sub_cancel_right] using C.sub_mem h y.property⟩

open Classical in
/-- Total observation, reserving none for a prefix with no completion. -/
def observePrefix (x : S → k) : Option (CodeState C S) :=
  if h : x ∈ puncture C S then some (prefixState C S ⟨x,h⟩) else none

theorem observePrefix_none (x : S → k) :
    observePrefix C S x = none ↔ continuations C S x = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,continuations_nonempty]
  unfold observePrefix
  split <;> simp_all

theorem observePrefix_eq_iff (x y : S → k) :
    observePrefix C S x = observePrefix C S y ↔ continuations C S x = continuations C S y := by
  by_cases hx : x ∈ puncture C S
  · by_cases hy : y ∈ puncture C S
    · simp only [observePrefix,dite_eq_left hx,dite_eq_left hy,Option.some.injEq]
      exact prefixState_eq_iff_continuations C S ⟨x,hx⟩ ⟨y,hy⟩
    have he := Set.not_nonempty_iff_eq_empty.mp (mt (continuations_nonempty C S y).mp hy)
    rw [(observePrefix_none C S y).mpr he,he,observePrefix_none]
  have he := Set.not_nonempty_iff_eq_empty.mp (mt (continuations_nonempty C S x).mp hx)
  rw [(observePrefix_none C S x).mpr he,he,eq_comm,observePrefix_none,eq_comm]

theorem codeState_subsingleton_iff :
    Subsingleton (CodeState C S) ↔ puncture C S = shortened C S := by
  constructor
  · intro h
    apply le_antisymm _ (shortened_le C S)
    intro x hx
    have he := (prefixState_eq_iff C S ⟨x,hx⟩ 0).mp (h.elim _ _)
    simpa using he
  intro h
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := codeState_surjective C S a
  obtain ⟨y,rfl⟩ := codeState_surjective C S b
  apply (prefixState_eq_iff C S _ _).mpr
  rw [← h]
  exact (puncture C S).sub_mem (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)

end Applications.Matroid.FieldPlucker

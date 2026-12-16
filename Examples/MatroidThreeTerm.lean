import Applications.Matroid.ThreeTermComponents
import Examples.MatroidWeakField

/-! # Two disjoint triples satisfy three-term relations without exchange -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidThreeTerm
open Applications.Matroid Applications.Matroid.FieldPlucker Set

abbrev Label := Bool × Fin 3

def block (a : Bool) (i : Fin 3) : Label := (a,i)

theorem block_injective (a : Bool) : Function.Injective (block a) :=
  fun _ _ h ↦ congrArg Prod.snd h

theorem first_eq {z : Label} {a : Bool} (hz : z ∈ range (block a)) : z.1 = a := by
  obtain ⟨i,rfl⟩ := hz
  rfl

open Classical in
def twoBlocks : PluckerCoordinates (ZMod 2) Label 3 where
  toFun x := if Function.Injective x ∧ ∃ a, range x = range (block a) then 1 else 0
  nonzero := ⟨block false, by rw [ite_eq_left ⟨block_injective _,false,rfl⟩]; exact one_ne_zero⟩
  repeated x i j h e := ite_eq_right (fun g ↦ h (g.1 e))
  swap x i j _ := by
    simp only [(Equiv.swap i j).injective_comp, (Equiv.swap i j).surjective.range_comp]
    simp [CharTwo.neg_eq]

theorem supported (a : Bool) : twoBlocks (block a) ≠ 0 := by
  cases a <;> simp [twoBlocks, block_injective]

theorem bases (D : Set Label) : twoBlocks.IsBase D ↔ ∃ a, D = range (block a) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    simp [twoBlocks] at hx
    simpa using or_iff_not_imp_left.mpr hx.2
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl,supported a⟩

/-- A nonzero product would give a difference of size at most one
(same block) or exactly four (distinct blocks), even allowing repeats in x. -/
theorem threeTerm : twoBlocks.ThreeTerm := by
  intro x y h
  change (∑ i, twoBlocks.relationTerms x y i) = 0
  apply Finset.sum_eq_zero
  intro i _
  unfold PluckerCoordinates.relationTerms
  by_cases hx : twoBlocks (x ∘ i.succAbove) = 0
  · simp [hx]
  by_cases hy : twoBlocks (Fin.cons (x i) y) = 0
  · simp [hy]
  exfalso
  obtain ⟨a,ha⟩ := (bases _).mp ((twoBlocks.isBase_range _).mpr hx)
  obtain ⟨b,hb⟩ := (bases _).mp ((twoBlocks.isBase_range _).mpr hy)
  rw [Fin.range_cons] at hb
  have hr : range x = insert (x i) (range (block a)) := by
    rw [← ha]
    apply Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      by_cases he : j = i
      · exact Or.inl (congrArg x he)
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
      exact Or.inr ⟨k,rfl⟩
    exact insert_subset (mem_range_self _) (range_comp_subset_range _ _)
  rw [hr] at h
  by_cases he : a = b
  · rw [he, ← hb] at h
    have hs : insert (x i) (insert (x i) (range y)) \ range y ⊆ {x i} := by
      rintro z ⟨hz,hn⟩
      simpa [hn] using hz
    have hl := ncard_le_ncard hs
    rw [h, ncard_singleton] at hl
    omega
  have hi : x i ∉ range y := by
    rintro ⟨j,hj⟩
    have e := twoBlocks.injective_of_ne_zero hy (a₁ := j.succ) (a₂ := 0)
    exact Fin.succ_ne_zero j (e (by simpa using hj))
  have hdis : Disjoint (insert (x i) (range (block a))) (range y) := by
    apply disjoint_left.mpr
    rintro z (rfl | hz) hzy
    · exact hi hzy
    exact he ((first_eq hz).symm.trans (first_eq (hb ▸ mem_insert_of_mem (x i) hzy)))
  have hn : x i ∉ range (block a) := fun hz ↦
    he ((first_eq hz).symm.trans (first_eq (hb ▸ mem_insert (x i) (range y))))
  rw [show insert (x i) (range (block a)) \ range y = insert (x i) (range (block a)) from
    Subset.antisymm sdiff_subset (fun _ hz ↦ ⟨hz, disjoint_left.mp hdis hz⟩), ncard_insert_of_notMem hn (finite_range _),
    ncard_range_of_injective (block_injective a)] at h
  simp at h

theorem isolated (a : Bool) {D : Set Label}
    (path : BasisPath twoBlocks.IsBase (range (block a)) D) : D = range (block a) := by
  induction path with
  | refl => rfl
  | step _ x y _ _ hn ih =>
    subst_vars
    obtain ⟨b,hb⟩ := (bases _).mp hn
    have he : b = a := by
      obtain ⟨i,hi⟩ : ∃ i, block a i ≠ x := by
        by_cases h : block a 0 = x
        · exact ⟨1, h ▸ (block_injective a).ne (by decide : (1 : Fin 3) ≠ 0)⟩
        exact ⟨0,h⟩
      exact (first_eq (z := block a i) (hb ▸ mem_insert_of_mem y
        (show block a i ∈ range (block a) \ {x} from ⟨mem_range_self i,hi⟩))).symm
    exact hb.trans (by rw [he])

theorem disconnected :
    ¬ BasisPath twoBlocks.IsBase (range (block false)) (range (block true)) := by
  intro path
  have h := isolated false path
  exact (by decide : true ≠ false) (first_eq (z := block true 0) (h ▸ mem_range_self 0))

theorem no_exchange : ¬ _root_.Matroid.ExchangeProperty twoBlocks.IsBase := by
  intro h
  exact disconnected (BasisPath.of_exchange h ⟨_,rfl,supported false⟩
    ⟨_,rfl,supported true⟩ (finite_range _))

theorem not_strong : ¬ twoBlocks.Strong := fun h ↦ no_exchange h.weak.1

theorem recovered (a : Bool) (D : Set Label) :
    (replacementMinors twoBlocks (supported a)).IsBase D ↔ D = range (block a) := by
  rw [replacementMinors_isBase_iff _ threeTerm]
  exact ⟨isolated a, fun h ↦ h.symm ▸ BasisPath.refl ⟨_,rfl,supported a⟩⟩

end Examples.MatroidThreeTerm

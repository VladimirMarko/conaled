import Applications.Matroid.SyndromeProduct
import Applications.Matroid.TrellisPeak

/-! # Live convolution support and continuation semantics -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker ColumnReduction FieldPlucker.CodeTrellis Set
variable {E : Type*} {r n : ℕ} (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

/-- Prefix syndrome and complementary suffix syndrome can both be attained. -/
def live (xs ys : List E) : Set (Fin r → Bit) :=
  {z | score v fee xs z ≠ ⊤ ∧ score v fee ys (-z) ≠ ⊤}

variable [Fintype E] {xs ys : List E}

theorem finite_score (hd : xs.Nodup) (z : Fin r → Bit) :
    score v fee xs z ≠ ⊤ ↔ z ∈ columnSpan v (labels xs) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
    obtain ⟨w,rfl,_⟩ := (score_le v fee hd z t).mp ht.ge
    exact contribution_mem _ _ _
  intro hz
  obtain ⟨w,hw,rfl⟩ := (mem_columnSpan v _ _).mp hz
  have he : (labels xs).indicator w = w := by
    funext i
    by_cases hi : i ∈ labels xs
    · exact indicator_of_mem hi _
    rw [indicator_of_notMem hi,Function.notMem_support.mp (mt (@hw i) hi)]
  have h := (score_le v fee hd _ (price fee xs w)).mpr
    ⟨w,by rw [contribution,he],le_rfl⟩
  exact ne_top_of_le_ne_top WithTop.coe_ne_top h

theorem live_range (hx : xs.Nodup) (hy : ys.Nodup) (hc : labels ys = (labels xs)ᶜ) :
    live v fee xs ys = Set.range (stateValue v (labels xs)) := by
  rw [stateValue_range]
  ext z
  change (_ ∧ _) ↔ z ∈ columnSpan v (labels xs) ∧ z ∈ columnSpan v (labels xs)ᶜ
  rw [finite_score v fee hx,finite_score v fee hy,hc,Submodule.neg_mem_iff]

/-- Exact quotient on completable prefixes. Dead prefixes have no live state. -/
theorem same_continuations (S : Set E) (x y : dependencySpace v) :
    contribution v S x.val = contribution v S y.val ↔
      continuations (dependencySpace v) S (x.val ∘ Subtype.val) =
      continuations (dependencySpace v) S (y.val ∘ Subtype.val) := by
  rw [← stateValue_codeState,← stateValue_codeState,(stateValue_injective v S).eq_iff]
  exact prefixState_eq_iff_continuations _ _ ((readCoordinates _ _).rangeRestrict x)
    ((readCoordinates _ _).rangeRestrict y)

/-- Any summary determining the possible suffixes needs at least this many
values, even if allowed to inspect an entire realizing word. -/
theorem live_minimal (hx : xs.Nodup) (hy : ys.Nodup) (hc : labels ys = (labels xs)ᶜ)
    {A : Type*} [Finite A] (f : dependencySpace v → A)
    (hf : ∀ x y, f x = f y →
      continuations (dependencySpace v) (labels xs) (x.val ∘ Subtype.val) =
      continuations (dependencySpace v) (labels xs) (y.val ∘ Subtype.val)) :
    (live v fee xs ys).ncard ≤ Nat.card A := by
  rw [live_range v fee hx hy hc,← Nat.card_coe_set_eq]
  choose c h using codeState_surjective (dependencySpace v) (labels xs)
  choose s hs using (fun z : Set.range (stateValue v (labels xs)) => z.property)
  apply Nat.card_le_card_of_injective (fun z => f (c (s z)))
  intro z u he
  have eq := (same_continuations v _ _ _).mpr (hf _ _ he)
  rw [← stateValue_codeState,← stateValue_codeState,h,h,hs,hs] at eq
  exact Subtype.ext eq

variable (e : Fin n ≃ E)

omit [Fintype E] in
theorem before_labels (i : Fin (n+1)) :
    labels ((List.ofFn e).take i.val) = beforeCut e i := by
  ext x
  simp only [mem_labels,List.mem_take_iff_getElem,beforeCut,mem_ofPred_eq]
  constructor
  · rintro ⟨j,hj,he⟩
    rw [List.getElem_ofFn] at he
    subst x
    rw [Equiv.symm_apply_apply]
    exact (lt_min_iff.mp hj).1
  intro h
  refine ⟨(e.symm x).val,by rw [List.length_ofFn]; exact lt_min h (e.symm x).isLt,?_⟩
  rw [List.getElem_ofFn]; exact e.apply_symm_apply x

def layerSupport (i : Fin (n+1)) :=
  live v fee ((List.ofFn e).take i.val) ((List.ofFn e).drop i.val)

theorem live_count (i : Fin (n+1)) :
    (layerSupport v fee e i).ncard = 2 ^ cutDimension e (dependencySpace v) i := by
  have hd := List.nodup_ofFn.mpr e.injective
  rw [layerSupport,live_range v fee (hd.take (i := i.val)) (hd.drop (i := i.val)) (by rw [before_labels,TrellisOrder.suffix]),
    before_labels,← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofInjective _ (stateValue_injective v _))]
  exact (state_count e (dependencySpace v) i).trans (by
    rw [Nat.card_eq_fintype_card]; rw [ZMod.card])

end Applications.Matroid.SyndromeDecoder

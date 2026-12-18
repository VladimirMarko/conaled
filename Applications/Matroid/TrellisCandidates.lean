import Applications.Matroid.TrellisOrder
import Applications.Matroid.SyndromeWork

/-! # Optimizing the actual number of suffix tests -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open SyndromeDecoder FieldPlucker ColumnReduction Module
variable {E : Type*} {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)
  (fee : E → Bit → ℤ)

/-- Instrument the decoder at the input of its feasibility filter. -/
def counted : List (Layer E r) → List (Node E r) → List (Node E r) × ℕ
  | [], t => (t,0)
  | l :: ls, t =>
    let cs := candidates fee l t
    let next := winners (cs.filter fun x ↦ l.feasible x.syndrome)
    let rest := counted ls next
    (rest.1,cs.length + rest.2)

theorem counted_output (ls : List (Layer E r)) (t : List (Node E r)) :
    (counted fee ls t).1 = ls.foldl (step fee) t := by
  induction ls generalizing t with
  | nil => rfl
  | cons l ls ih => exact ih (step fee t l)

def tests (xs : List E) : ℕ := (counted fee (prepare p v xs) [initial]).2

variable [Fintype E]

theorem remaining {xs es : List E} {t : List (Node E r)} (hd : es.Nodup)
    (hc : labels es = (labels xs)ᶜ) (h : Invariant v fee xs t) :
    (counted fee (prepare p v es) t).2 = price (dependencySpace v) .tests es := by
  induction es generalizing xs t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,ht⟩ := next_cut hd hc
    let l := layer p v e es
    have hn : Invariant v fee (e :: xs) (step fee t l) :=
      ⟨sound_step p v fee he ht h.sound,dominates_step p v fee he ht h.dominates,winners_nodup _⟩
    change (candidates fee l t).length + (counted fee (prepare p v es) (step fee t l)).2 = _
    rw [candidates_length,state_bound v fee h,ih (List.nodup_cons.mp hd).2 ht hn,
      price_cons,charge,dimension,hc,← (complementState _ _).finrank_eq]

theorem tests_eq (e : Fin n ≃ E) :
    tests p v fee (List.ofFn e) = price (dependencySpace v) .tests (List.ofFn e) := by
  apply remaining p v fee (List.nodup_ofFn.mpr e.injective) _ (start v fee)
  ext x
  simp [List.mem_ofFn,e.surjective x]

variable [DecidableEq E]

theorem tests_attained : tests p v fee (optimize p v .tests).order = (optimize p v .tests).value := by
  rw [← permutation_order,tests_eq,attained]

theorem tests_optimal (e : Fin n ≃ E) :
    tests p v fee (optimize p v .tests).order ≤ tests p v fee (List.ofFn e) := by
  rw [tests_attained,tests_eq]
  exact minimum _ _ _ _

/-- Optimize the ordering, then minimize signed word cost in that ordering. -/
def orderedDecode (o : Objective) : Vector Bit n :=
  decode p v fee (optimize p v o).order

theorem orderedDecode_optimal (o : Objective) :
    let w := (orderedDecode p v fee o).get ∘ p
    w ∈ dependencySpace v ∧ ∀ u ∈ dependencySpace v, ∑ e, fee e (w e) ≤ ∑ e, fee e (u e) :=
  decode_optimal p v fee (nodup_order p v o) (covers p v o)

end Applications.Matroid.TrellisOrder

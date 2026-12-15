import Applications.Resources.EditedFirstHit
import Applications.Incremental.Future

/-! A threshold request probes each prefix. A contribution assignment
probes the threshold when there are at least two positions left. -/
open Dijkstra.Store
namespace Resources.FirstHitScan.Edited
open MeasuredLoop Retained
variable {n : Nat}

variable {i a : Nat}

theorem sum_succ (r : Nat → Nat) (i k : Nat) :
    sumPrefix r i (k+1) = sumPrefix r i k + r (i+k) := by
  induction k generalizing i with
  | zero => simp [sumPrefix]
  | succ k ih =>
    change r i + sumPrefix r (i+1) (k+1) = r i + sumPrefix r (i+1) k + r (i+(k+1))
    rw [ih]
    rw [← Nat.add_assoc,show i+1+k = i+(k+1) by omega]

theorem sum_mono (r : Nat → Nat) (i : Nat) {k l : Nat} (h : k ≤ l) :
    sumPrefix r i k ≤ sumPrefix r i l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [sum_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem crossing (hi : i ≤ n) (a : Nat) (v : Rows n) (t k : Nat) (valid : i+k ≤ n) :
    let out := meaning i a ⟨v,t⟩
    t ≤ a + sumPrefix (read v) i k ↔ out.1 ≤ i+k ∧ t ≤ out.2 := by
  let x : Input n := ⟨v,t⟩
  let s := start i a x
  have e := (laws hi a).observe x _ (start_good hi a x)
  change s.result.out = meaning i a ⟨v,t⟩ at e
  obtain ⟨bound,stop,last,prior⟩ := (source_correct (start_good hi a x).ran hi).1
  change s.result.out = (i+s.result.steps,a+sumPrefix (read v) i s.result.steps) at stop
  dsimp only
  rw [← e,stop]
  simp only [Nat.add_le_add_iff_left]
  constructor
  · intro le
    have step : s.result.steps ≤ k := by
      by_contra h
      exact Nat.not_le_of_gt (prior k (Nat.lt_of_not_le h)).2 le
    refine ⟨step,?_⟩
    rcases last with last|last
    · change s.result.out.1 = n at last
      rw [stop] at last
      have e : k = s.result.steps := by simp only at last; omega
      exact e ▸ le
    · change t ≤ s.result.out.2 at last
      rw [stop] at last
      exact last
  · rintro ⟨steps,le⟩
    exact le.trans (Nat.add_le_add_left (sum_mono _ _ steps) _)

theorem thresholds_separate (hi : i ≤ n) (a : Nat) (v w : Rows n)
    (h : ∀ t, meaning i a ⟨v,t⟩ = meaning i a ⟨w,t⟩) :
    ∀ j, i ≤ j → j < n → read v j = read w j := by
  have equal (k : Nat) (le : i+k ≤ n) :
      sumPrefix (read v) i k = sumPrefix (read w) i k := by
    have p (t : Nat) := crossing hi a v t k le
    have q (t : Nat) := crossing hi a w t k le
    have iff (t : Nat) :
        t ≤ a + sumPrefix (read v) i k ↔ t ≤ a + sumPrefix (read w) i k := by
      dsimp only at p q
      rw [p,q,h]
    have l := (iff _).mp le_rfl
    have r := (iff _).mpr le_rfl
    omega
  intro j lo bound
  have p := equal (j-i) (by omega)
  have q := equal (j-i+1) (by omega)
  rw [sum_succ,sum_succ,p,Nat.add_sub_of_le lo] at q
  exact Nat.add_left_cancel q

open Incremental
def Guards (n i a t u : Nat) : Prop :=
  (i < n → (t ≤ a ↔ u ≤ a)) ∧ (i+1 < n → ∀ b, (t ≤ a+b ↔ u ≤ a+b))

theorem prefix_stop (hi : i ≤ n) (a : Nat) (v : Rows n) (t k : Nat) (valid : i+k < n) :
    (meaning i a ⟨v,t⟩).1 ≤ i+k ↔ t ≤ a + sumPrefix (read v) i k := by
  have c := crossing hi a v t k valid.le
  have h := start_good hi a (⟨v,t⟩ : Input n)
  have last := (source_correct h.ran hi).1.2.2.1
  have e := (laws hi a).observe _ _ h
  change (start i a ⟨v,t⟩).result.out = meaning i a ⟨v,t⟩ at e
  dsimp only at c
  rw [c,← e]
  exact ⟨fun l => ⟨l,last.resolve_left (by omega)⟩,And.left⟩

theorem necessary (hi : i ≤ n) (a : Nat) {x y : Input n}
    (h : ∀ ds : List (Edit n), ds.length ≤ 1 →
      Future.answers applyEdit (meaning i a) x ds = Future.answers applyEdit (meaning i a) y ds) :
    (∀ j, i ≤ j → j < n → read x.rows j = read y.rows j) ∧
    Guards n i a x.threshold y.threshold := by
  refine ⟨thresholds_separate hi a _ _ (fun t => h [.threshold t] (by simp)),?_,?_⟩
  · intro bound
    have e : meaning i a x = meaning i a y := h [] (by simp)
    have p := prefix_stop hi a x.rows x.threshold 0 bound
    have q := prefix_stop hi a y.rows y.threshold 0 bound
    rw [← show (⟨x.rows,x.threshold⟩ : Input n) = x from rfl] at e
    rw [e] at p
    simpa [sumPrefix] using p.symm.trans q
  · intro bound b
    let j : Fin n := ⟨i,by omega⟩
    have e : meaning i a (applyEdit x (.set j b)) = meaning i a (applyEdit y (.set j b)) :=
      h [.set j b] (by simp)
    simp only [applyEdit] at e
    have p := prefix_stop hi a (write x.rows j b) x.threshold 1 bound
    have q := prefix_stop hi a (write y.rows j b) y.threshold 1 bound
    rw [e] at p
    have lo : i < n := by omega
    simpa [sumPrefix,read,finiteRead,lo,j,lookup_write] using p.symm.trans q

def Same (i a : Nat) (x y : Input n) : Prop :=
  (∀ j, i ≤ j → j < n → read x.rows j = read y.rows j) ∧
  Guards n i a x.threshold y.threshold

theorem Same.next {x y : Input n} (h : Same i a x y) (d : Edit n) :
    Same i a (applyEdit x d) (applyEdit y d) := by
  cases d with
  | threshold t => exact ⟨h.1,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  | set p v =>
    refine ⟨?_,h.2⟩
    intro j l r
    by_cases e : j = p.val
    · subst j
      simp [applyEdit,read,finiteRead,p.isLt,lookup_write]
    · simp only [applyEdit,away _ _ _ e,h.1 _ l r]

theorem stop_now {x : Input n} (stop : n ≤ i ∨ x.threshold ≤ a) :
    meaning i a x = (i,a) := by
  have p : done n (i,a,x.threshold) = true := (done_iff _ _).mpr stop
  rw [meaning,native_of_steps (Steps.stop (f := step (read x.rows)) p)]

theorem final_cell {x : Input n} (one : i+1 = n) (active : a < x.threshold) :
    meaning i a x = (i+1,a+read x.rows i) := by
  have p : done n (i,a,x.threshold) = false := by simp [done];omega
  have q : done n (step (read x.rows) (i,a,x.threshold)) = true :=
    (done_iff _ _).mpr (.inl one.ge)
  rw [meaning,native_of_steps (Steps.step p (Steps.stop q))]
  rfl

theorem Same.observe (hi : i ≤ n) {x y : Input n} (h : Same i a x y) :
    meaning i a x = meaning i a y := by
  by_cases endPos : n ≤ i
  · rw [stop_now (.inl endPos), stop_now (.inl endPos)]
  have lt : i < n := by omega
  have b := h.2.1 lt
  by_cases done : x.threshold ≤ a
  · rw [stop_now (.inr done),stop_now (.inr (b.mp done))]
  have more : a < y.threshold := by omega
  by_cases one : i+1 = n
  · rw [final_cell one (by omega),final_cell one more,h.1 _ le_rfl lt]
  have p := h.2.2 (by omega) (x.threshold-a)
  have q := h.2.2 (by omega) (y.threshold-a)
  have e : x.threshold = y.threshold := by omega
  have g := start_good hi a x
  have bound := (source_correct g.ran hi).1.1
  have t := transport (q := read y.rows) g.ran
    (fun j l r => (h.1 j l (by simp only at r bound;omega)).symm)
  rw [meaning,meaning,← e,native_of_steps g.ran,native_of_steps t]

theorem answers_iff (hi : i ≤ n) (a : Nat) (x y : Input n) :
    Future.answers applyEdit (meaning i a) x = Future.answers applyEdit (meaning i a) y ↔
    Same i a x y := by
  refine ⟨fun h => necessary hi a (fun ds _ => congrFun h ds),?_⟩
  intro h
  funext ds
  induction ds generalizing x y with
  | nil => exact h.observe hi
  | cons d ds ih => exact ih _ _ (h.next d)

theorem short_witness (hi : i ≤ n) (a : Nat) {x y : Input n} (h : ¬ Same i a x y) :
    ∃ ds : List (Edit n), ds.length ≤ 1 ∧
      Future.answers applyEdit (meaning i a) x ds ≠ Future.answers applyEdit (meaning i a) y ds := by
  by_contra! e
  exact h (necessary hi a e)

theorem shared {r : Stateful.Ops (changes n) (replacement (Nat × Nat))}
    {V : Input n → r.State → Prop} (hi : i ≤ n) (laws : Stateful.Laws (meaning i a) r V)
    {x y : Input n} {s : r.State} (hx : V x s) (hy : V y s) : Same i a x y :=
  (answers_iff hi a x y).mp (Future.shared_state laws hx hy)
end Resources.FirstHitScan.Edited

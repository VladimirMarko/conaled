import SquareKit.PartialLoop

/-! Interrupted execution with witness-dependent budgets. The last index
of a state relation is the potential available at that particular pair.
No decoding or potential function is required. -/
namespace PartialLoop
open SelectedFixedPoint
variable {S T U A : Type} {a : Body S A S} {b : Body T A T} {c : Body U A U}
  {R : T → S → Nat → Prop} {P : U → T → Nat → Prop} {k l : Nat}

/-- Only pending observations have a continuation to finance. -/
def Matches (R : T → S → Nat → Prop) (k p n m : Nat) : A ⊕ T → A ⊕ S → Prop
  | .inl x, .inl y => x = y
  | .inr t, .inr s => ∃ q, R t s q ∧ n + q ≤ p + k*m
  | _, _ => False

def RelRefinement (b : Body T A T) (a : Body S A S) (R : T → S → Nat → Prop)
    (k : Nat) : Prop :=
  ∀ ⦃t s p⦄, R t s p → ∀ n, ∃ m ≤ n,
    Matches R k p n m (run b n (.inr t)) (run a m (.inr s))

namespace RelRefinement

theorem of_step (step : ∀ ⦃t s p⦄, R t s p → ∃ i ≤ 1,
    Matches R k p 1 i (denote b t) (run a i (.inr s))) :
    RelRefinement b a R k := by
  intro t s p h n
  induction n generalizing t s p with
  | zero => exact ⟨0, le_rfl, p, h, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi, e⟩ := step h
    rw [tick]
    cases hb : denote b t <;> cases ha : run a i (.inr s) <;>
      rw [hb, ha] at e
    · exact ⟨i, by omega, by rw [delivered, ha]; exact e⟩
    · exact False.elim e
    · exact False.elim e
    · obtain ⟨q, hq, cost⟩ := e
      obtain ⟨j, hj, e'⟩ := ih hq
      refine ⟨j+i, by omega, ?_⟩
      have add (z : A ⊕ S) : run a (j+i) z = run a j (run a i z) :=
        Function.iterate_add_apply _ _ _ _
      rw [add, ha]
      generalize run b n _ = z, run a j _ = w at e' ⊢
      cases z <;> cases w <;> simp only [Matches] at *
      · exact e'
      · obtain ⟨r, hr, bound⟩ := e'
        exact ⟨r, hr, by rw [Nat.mul_add]; omega⟩

/-- Paste through the same intermediate state, including its two credits. -/
def Via (P : U → T → Nat → Prop) (R : T → S → Nat → Prop) (l : Nat)
    (u : U) (s : S) (p : Nat) : Prop :=
  ∃ t q r, P u t q ∧ R t s r ∧ p = q + l*r

theorem comp (outer : RelRefinement c b P l) (inner : RelRefinement b a R k) :
    RelRefinement c a (Via P R l) (l*k) := by
  rintro u s _ ⟨t,q,r,hq,hr,rfl⟩ n
  obtain ⟨i, hi, e⟩ := outer hq n
  obtain ⟨j, hj, e'⟩ := inner hr i
  refine ⟨j, hj.trans hi, ?_⟩
  cases hc : run c n (.inr u) <;> cases hb : run b i (.inr t) <;> cases ha : run a j (.inr s)
    <;> rw [hc, hb] at e <;> rw [hb, ha] at e'
    <;> simp only [Matches] at *
  · exact e.trans e'
  · obtain ⟨v, hv, cost⟩ := e
    obtain ⟨w, hw, bound⟩ := e'
    refine ⟨v+l*w, ⟨_,v,w,hv,hw,rfl⟩, ?_⟩
    have scaled := Nat.mul_le_mul_left l bound
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at scaled
    omega

/-- Every cut uses the preceding residual and its actual remaining potential.
The second list records the logical budgets through the first delivery.
Delivery ends the history because additional fuel cannot change an answer. -/
inductive History (b : Body T A T) (a : Body S A S) (R : T → S → Nat → Prop)
    (k : Nat) : T → S → Nat → List Nat → List Nat → Prop where
  | nil {t s p} : R t s p → History b a R k t s p [] []
  | done {t s p n m x ns} : R t s p → m ≤ n →
      run b n (.inr t) = .inl x → run a m (.inr s) = .inl x →
      History b a R k t s p (n :: ns) [m]
  | pause {t s p n m u v q ns ms} : R t s p → m ≤ n →
      run b n (.inr t) = .inr u → run a m (.inr s) = .inr v →
      n + q ≤ p + k*m → History b a R k u v q ns ms →
      History b a R k t s p (n :: ns) (m :: ms)

variable {t : T} {s : S} {p : Nat}

theorem sessions (h : RelRefinement b a R k) (start : R t s p) (ns : List Nat) :
    ∃ ms, History b a R k t s p ns ms := by
  induction ns generalizing t s p with
  | nil => exact ⟨[], .nil start⟩
  | cons n ns ih =>
    obtain ⟨m, hm, e⟩ := h start n
    cases hb : run b n (.inr t) <;> cases ha : run a m (.inr s) <;>
      rw [hb, ha] at e <;> simp only [Matches] at e
    · exact ⟨[m], .done start hm hb (ha.trans (congrArg Sum.inl e.symm))⟩
    · obtain ⟨q, hq, cost⟩ := e
      obtain ⟨ms,hms⟩ := ih hq
      exact ⟨m :: ms, .pause start hm hb ha cost hms⟩

/-- Paste actual schedules. The inner history runs for exactly the budgets
chosen by the outer history at each cut, through the first delivery. -/
theorem History.comp {u : U} {q : Nat} {ns ms js : List Nat}
    (outer : History c b P l u t q ns ms) (inner : History b a R k t s p ms js) :
    History c a (Via P R l) (l*k) u s (q + l*p) ns js := by
  induction outer generalizing s p js with
  | nil h =>
    cases inner with
    | nil g => exact .nil ⟨_,_,_,h,g,rfl⟩
  | done h hi hc hb =>
    cases inner with
    | done g hj hb' ha =>
      rw [hb] at hb'
      cases hb'
      exact .done ⟨_,_,_,h,g,rfl⟩ (hj.trans hi) hc ha
    | pause _ _ hb' => rw [hb] at hb'; contradiction
  | pause h hi hc hb cost _ ih =>
    cases inner with
    | done _ _ hb' => rw [hb] at hb'; contradiction
    | pause g hj hb' ha bound rest =>
      rw [hb] at hb'
      cases hb'
      refine .pause ⟨_,_,_,h,g,rfl⟩ (hj.trans hi) hc ha ?_ (ih rest)
      have scaled := Nat.mul_le_mul_left l bound
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at scaled
      omega

/-- The recorded schedule itself pays for the entire pending run. -/
theorem History.total {ns ms : List Nat} (h : History b a R k t s p ns ms) :
    ms.sum ≤ ns.sum ∧ Matches R k p ns.sum ms.sum
      (run b ns.sum (.inr t)) (run a ms.sum (.inr s)) := by
  have add {X : Type} (d : Body X A X) (n : Nat) (ns : List Nat) (z : A ⊕ X) :
      run d (n :: ns).sum z = run d ns.sum (run d n z) := by
    rw [List.sum_cons, Nat.add_comm]
    exact Function.iterate_add_apply _ _ _ _
  induction h with
  | nil start => exact ⟨le_rfl, _, start, by simp⟩
  | done _ le hb ha =>
    rw [add, add, hb, ha, delivered, delivered]
    exact ⟨by simp; omega, rfl⟩
  | pause _ le hb ha cost _ ih =>
    rw [add, add, hb, ha]
    obtain ⟨bound,e⟩ := ih
    refine ⟨Nat.add_le_add le bound, ?_⟩
    generalize run b _ _ = z, run a _ _ = w at e ⊢
    cases z <;> cases w <;> simp only [Matches] at *
    · exact e
    · obtain ⟨r, hr, last⟩ := e
      exact ⟨r, hr, by rw [List.sum_cons, List.sum_cons, Nat.mul_add]; omega⟩

theorem progress (h : RelRefinement b a R k) (start : R t s p) {n : Nat} {u : T}
    (pending : run b n (.inr t) = .inr u) (long : p < n) :
    ∃ m ≤ n, 0 < m ∧ ∃ v q, run a m (.inr s) = .inr v ∧ R u v q ∧ n + q ≤ p + k*m := by
  obtain ⟨m, hm, e⟩ := h start n
  rw [pending] at e
  cases ha : run a m (.inr s) <;> rw [ha] at e <;> simp only [Matches] at e
  obtain ⟨q, hq, cost⟩ := e
  refine ⟨m, hm, ?_, _, q, ha, hq, cost⟩
  cases m with
  | zero => simp at cost; omega
  | succ => omega

theorem deadline (h : RelRefinement b a R k) (start : R t s p) (rate : 0 < k)
    (n : Nat) (x : A) (done : run a n (.inr s) = .inl x) :
    run b (p + k*n) (.inr t) = .inl x := by
  obtain ⟨m, _, e⟩ := h start (p + k*n)
  have extend : ∀ j, run a (j+n) (.inr s) = .inl x := by
    intro j
    rw [run, Function.iterate_add_apply]
    exact (congrArg (run a j) done).trans (delivered a j x)
  cases hb : run b (p + k*n) (.inr t) <;> cases ha : run a m (.inr s) <;>
    rw [hb, ha] at e <;> simp only [Matches] at e
  · have eq := extend m
    rw [Nat.add_comm, run, Function.iterate_add_apply] at eq
    rw [← e] at ha
    exact congrArg Sum.inl (Sum.inl.inj (((delivered a n _).symm.trans (congrArg (run a n) ha.symm)).trans eq))
  · obtain ⟨q, _, cost⟩ := e
    have hn : n ≤ m := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt rate
      omega
    have eq := extend (m-n)
    rw [Nat.sub_add_cancel hn, ha] at eq
    contradiction

theorem selected (h : RelRefinement b a R k) (start : R t s p) (rate : 0 < k) (x : A) :
    x ∈ solution (operator (denote b)) t ↔ x ∈ solution (operator (denote a)) s := by
  rw [adequate, adequate]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, _, e⟩ := h start n
    rw [hn] at e
    cases ha : run a m (.inr s) <;> rw [ha] at e <;> simp only [Matches] at e
    exact ⟨m, ha.trans (congrArg Sum.inl e.symm)⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, h.deadline start rate n x hn⟩

end RelRefinement
end PartialLoop

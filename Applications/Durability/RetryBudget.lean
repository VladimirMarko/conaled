import Applications.Durability.RetryChoice

/-! Rank excess funds one purchase. Bound paid selector updates
and compare the number of states needed for a deterministic delay. -/
namespace Durability.RetryChoice

def crossed (fee credit extra : Nat) := decide (fee ≤ credit + extra)

/-- One compulsory fetch at each step. Before purchase an excess of e is
followed by a selector write if credit changes, or a fee including the
selector write on purchase. -/
def spend (fee credit : Nat) : List Nat → Nat
  | [] => 0
  | e::es =>
    1 + e + if crossed fee credit e then fee + es.length
      else (if e = 0 then 0 else 1) + spend fee (credit+e) es

theorem defer_bound (fee credit : Nat) (es : List Nat) :
    spend fee credit es ≤ 2*es.length + es.sum +
      (if fee ≤ credit + es.sum then fee else 0) := by
  induction es generalizing credit with
  | nil => simp [spend]
  | cons e es ih =>
    have := ih (credit+e)
    simp only [spend,crossed,decide_eq_true_eq,List.length_cons,List.sum_cons]
    by_cases h : fee ≤ credit + e + es.sum <;> simp only [← Nat.add_assoc credit e es.sum,h,ite_true,ite_false] at this ⊢
    all_goals repeat' split
    all_goals omega

theorem purchase_bound (fee credit cap : Nat) (es : List Nat)
    (lo : credit < fee) (h : ∀ e ∈ es, e ≤ cap) :
    spend fee credit es + credit ≤ 2*es.length + 2*fee + cap := by
  induction es generalizing credit with
  | nil => simp only [spend,List.length_nil]; omega
  | cons e es ih =>
    have bound := h e (.head _)
    have next := ih (credit+e) (h := fun j hj => h j (.tail _ hj))
    simp only [spend,crossed,decide_eq_true_eq,List.length_cons]
    repeat' split
    all_goals omega

theorem variable_price (fee : Nat) (es : List Nat) (pos : 0 < fee)
    (h : ∀ e ∈ es, e ≤ fee) :
    spend fee 0 es ≤ 3*(es.length + min es.sum fee) := by
  have a := purchase_bound fee 0 fee es pos h
  have b := defer_bound fee 0 es
  split at b <;> omega

theorem repeated_price (fee extra q : Nat) (pos : 0 < fee) :
    spend fee 0 (List.replicate (q+1) extra) ≤ 2*(extra+1 + optimum extra q fee) := by
  have a := purchase_bound fee 0 extra (List.replicate (q+1) extra) pos
    (by intro e h; simp [List.eq_of_mem_replicate h])
  have b := defer_bound fee 0 (List.replicate (q+1) extra)
  simp only [List.length_replicate,List.sum_replicate_nat,Nat.add_mul,Nat.one_mul] at a b
  simp only [optimum,buy,defer,Nat.zero_mul]
  split at b <;> omega

theorem large_last (t : Nat) (long : 3 ≤ t) :
    let fee := t+1
    let es := [1,t-1,t-1]
    spend fee 0 es = 3*fee+2 ∧ es.length + es.sum ≥ fee+4 := by
  dsimp only
  simp only [spend,crossed,decide_eq_true_eq,List.length_cons,List.length_nil,
    List.sum_cons,List.sum_nil]
  repeat' split
  all_goals omega

variable {S : Type} (step : S → Option S)

/-- One fixed successful request, repeated from the same directory.
None purchases at this boundary. Some persists a new policy state. -/
def Delay (s : S) : Nat → Prop
  | 0 => step s = none
  | n+1 => ∃ t, step s = some t ∧ Delay t n

theorem unique_delay {s : S} {m n : Nat} (h : Delay step s m) (u : Delay step s n) : m = n := by
  induction m generalizing s n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨_,e,_⟩ := u
      rw [Delay,e] at h
      contradiction
  | succ m ih =>
    obtain ⟨t,e,v⟩ := h
    cases n with
    | zero => rw [Delay,e] at u; contradiction
    | succ n =>
      obtain ⟨w,g,x⟩ := u
      have eq := Option.some.inj (e.symm.trans g)
      cases eq
      exact congrArg Nat.succ (ih v x)

theorem possible_delays {s : S} {n : Nat} (h : Delay step s n) (m : Nat) (le : m ≤ n) :
    ∃ t, Delay step t m := by
  induction n generalizing s with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨s,h⟩
  | succ n ih =>
    by_cases e : m = n+1
    · exact ⟨s,e.symm ▸ h⟩
    obtain ⟨t,_,d⟩ := h
    exact ih d (by omega)

def HoldsAtMost (S : Type) (c : Nat) :=
  ∀ n : Nat, ∀ f : Fin n → S, (∀ i j, f i = f j → i = j) → n ≤ c

theorem delay_bound {s : S} {n c : Nat} (size : HoldsAtMost S c) (h : Delay step s n) :
    n+1 ≤ c := by
  have e (i : Fin (n+1)) := possible_delays step h i.val (Nat.le_of_lt_succ i.isLt)
  apply size (n+1) (fun i => Classical.choose (e i))
  intro i j eq
  have a := Classical.choose_spec (e i)
  rw [eq] at a
  exact Fin.ext (unique_delay step a (Classical.choose_spec (e j)))

/-- Lower bound even if credit changes were free. If the first
purchase has delay n, it has happened by the end of n+1 requests. -/
def PaysAtLeast (s : S) (extra fee q cost : Nat) :=
  ((∀ n ≤ q, ¬Delay step s n) → (q+1)*(extra+1) ≤ cost) ∧
    (∀ n ≤ q, Delay step s n → fee ≤ cost)

theorem limited_loss {c fee k extra : Nat} (size : HoldsAtMost S c)
    (big : k * (c * (extra+1)) < fee) (high : k ≤ extra) (s : S) :
    ∃ q, ∀ cost, PaysAtLeast step s extra fee q cost →
      k*(extra+1 + optimum extra q fee) < cost := by
  by_cases buy : ∃ n, Delay step s n
  · obtain ⟨n,h⟩ := buy
    refine ⟨n,fun cost g => ?_⟩
    have lo := g.2 n (Nat.le_refl _) h
    have count := delay_bound step size h
    have cap := Nat.mul_le_mul_right (extra+1) count
    have a := (optimal extra n fee).2.1
    simp only [defer] at a
    rw [Nat.succ_mul,Nat.mul_succ] at cap
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega)) big) lo
  · let q := k*(extra+1+fee)
    refine ⟨q,fun cost g => ?_⟩
    have lo := g.1 fun n _ h => buy ⟨n,h⟩
    have a := (optimal extra q fee).2.2 0 (Nat.zero_le _)
    simp only [RetryChoice.buy,Nat.zero_mul] at a
    have u : k*(extra+1 + optimum extra q fee) ≤ q + k*q := by
      have ht := Nat.mul_le_mul_left k (show extra+1 + optimum extra q fee ≤ extra+1+fee+q by omega)
      rw [Nat.mul_add k (extra+1+fee)] at ht
      exact ht
    have v := Nat.mul_le_mul_right q high
    rw [Nat.succ_mul,Nat.mul_succ,Nat.mul_comm q extra] at lo
    omega

variable (extra fee : Nat)

/-- Direct fetches and the purchase fee only. Omit hint writes,
so every implementation pays at least this much. -/
def floorCost (s : S) : Nat → Nat
  | 0 => 0
  | q+1 => extra+1 + match step s with
    | none => fee+q
    | some t => floorCost t q

theorem floorCost_lower (s : S) (q : Nat) :
    PaysAtLeast step s extra fee q (floorCost step extra fee s (q+1)) := by
  induction q generalizing s with
  | zero =>
    rw [floorCost]
    cases e : step s with
    | none => simp [PaysAtLeast,Delay,e]
    | some t =>
      refine ⟨fun _ => by simp [floorCost],?_⟩
      intro n le d
      obtain rfl := Nat.eq_zero_of_le_zero le
      rw [Delay,e] at d
      contradiction
  | succ q ih =>
    rw [floorCost]
    cases e : step s with
    | none =>
      exact ⟨fun no => False.elim (no 0 (Nat.zero_le _) e),fun _ _ _ => Nat.le_trans (Nat.le_add_right fee (q+1)) (Nat.le_add_left ..)⟩
    | some t =>
      dsimp only
      constructor
      · intro endLater
        have prev := (ih t).1 fun i hi d => endLater (i+1) (by omega) ⟨t,e,d⟩
        rw [Nat.succ_mul]
        omega
      · intro n le d
        cases n with
        | zero => rw [Delay,e] at d; contradiction
        | succ n =>
          obtain ⟨y,f,a⟩ := d
          have eq := Option.some.inj (e.symm.trans f)
          cases eq
          have := (ih t).2 n (by omega) a
          omega

end Durability.RetryChoice

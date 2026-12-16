import Applications.Durability.RetryMemory

/-! One state represents two possible amounts of accumulated rank excess.
On stable runs the observed excess resolves the ambiguity. -/

namespace Durability.RetryChoice
namespace Paired

/-- A constant excess of at least two divides exactly one of the candidates
when the state arose from that constant run. -/
def guess (i e : Nat) : Nat :=
  if (2*i+1)%e = 0 then 2*i+1 else 2*i

theorem exact_guess {i e k : Nat} (high : 2 ≤ e) (h : k*e/2 = i) :
    guess i e = k*e := by
  unfold guess
  split
  next a =>
    apply Decidable.byContradiction
    intro ne
    rw [show 2*i+1 = k*e+1 by omega,Nat.mul_comm k e,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 1 < e)] at a
    contradiction
  next a =>
    apply Decidable.byContradiction
    intro ne
    rw [show 2*i+1 = k*e by omega,Nat.mul_mod_left] at a
    contradiction

variable (t : Nat)

abbrev Slot (t : Nat) := Fin ((t+1)/2)

def step (e : Nat) (i : Slot t) : Option (Slot t) :=
  if e ≤ 1 then some i
  else if h : guess i.val e + e < t then some ⟨(guess i.val e + e)/2,by omega⟩
  else none

variable {S : Type} [DecidableEq S] (rule : Nat → S → Option S)

abbrev price := bill t (step t)

theorem bounds (i : Slot t) (es : List Nat) (cap : ∀ e ∈ es, e ≤ t+1) :
    price t i es ≤ 3*(es.length+es.sum)+2*i.val ∧
    price t i es + 2*i.val ≤ 3*(es.length+(t+1)) := by
  induction es generalizing i with
  | nil => simp [price,bill]; omega
  | cons e es ih =>
    have head := cap e (.head _)
    have tail : ∀ x ∈ es, x ≤ t+1 := fun _ h => cap _ (.tail _ h)
    have range : 2*i.val ≤ guess i.val e ∧ guess i.val e ≤ 2*i.val+1 := by
      unfold guess
      split <;> omega
    rw [price,bill,List.length_cons,List.sum_cons]
    cases s : step t e i with
    | none =>
      have big : t ≤ guess i.val e + e := by
        unfold step at s
        split at s <;> first | contradiction | split at s <;> first | contradiction | omega
      change 1+e+(t+1+es.length) ≤ _ ∧ 1+e+(t+1+es.length)+_ ≤ _
      omega
    | some j =>
      have := ih j tail
      change 1+e+((if i = j then 0 else 1)+price t j es) ≤ _ ∧
        1+e+((if i = j then 0 else 1)+price t j es)+_ ≤ _
      unfold step at s
      split at s
      · obtain rfl := Option.some.inj s
        simp only [ite_true,Nat.zero_add]
        omega
      split at s
      · obtain rfl := Option.some.inj s
        simp only at this
        split <;> omega
      contradiction

def start (pos : 0 < t) : Slot t := ⟨0, by omega⟩

theorem changing (pos : 0 < t) (es : List Nat) (cap : ∀ e ∈ es, e ≤ t+1) :
    price t (start t pos) es ≤ 3*(es.length + min es.sum (t+1)) := by
  have := bounds t (start t pos) es cap
  simp only [start] at this ⊢
  omega

theorem transfer {e n k : Nat} (high : 2 ≤ e) (i : Slot t)
    (ok : k*e/2 = i.val) (lo : (k+n)*e < t) (hi : t ≤ (k+n+1)*e) :
    Delay (step t e) i n := by
  induction n generalizing k i with
  | zero =>
    rw [Nat.add_zero,Nat.succ_mul] at hi
    simp [Delay,step,exact_guess high ok,show ¬e ≤ 1 by omega,Nat.not_lt.mpr hi]
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.add_right_comm k n 1] at lo hi
    have a := Nat.mul_le_mul_right e (Nat.le_add_right (k+1) n)
    have b : (k+1)*e < t := Nat.lt_of_le_of_lt a lo
    let j : Slot t := ⟨(k+1)*e/2,by omega⟩
    refine ⟨j,?_,ih j (k := k+1) rfl lo hi⟩
    rw [Nat.succ_mul] at b
    simp [step,exact_guess high ok,show ¬e ≤ 1 by omega,b,j,Nat.succ_mul]

theorem stable (pos : 0 < t) (e : Nat) :
    Twice (step t e) e (t+1) (start t pos) := by
  by_cases low : e ≤ 1
  · intro q
    have h := sufficient t t (by omega) pos e q
    rw [steady _ _ _ (show meter t t e 0 = some 0 by simp [meter,low])] at h
    rw [steady _ _ _ (show step t e (start t pos) = some _ by simp [step,low])]
    exact h
  have high : 2 ≤ e := by omega
  have fits := Nat.mul_le_mul_left (t+1) high
  obtain ⟨n,_,lo,hi⟩ := deadline t t e high (by omega) 0 (by simpa using pos)
  have d := transfer t high (start t pos) (k := 0) (by simp [start]) lo hi
  simp only [Fin.val_zero,Nat.zero_add] at lo hi
  exact threshold _ _ _ d lo hi

theorem large_jump (pos : 3 ≤ t) :
    price t (start t (by omega)) [0,t-1,t-1] = 3*t+3 := by
  have a : guess 0 (t-1) = 0 := by
    simp only [guess,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < t-1)]
    decide
  let j : Slot t := ⟨(t-1)/2,by omega⟩
  have b : step t (t-1) (start t (by omega)) = some j := by
    simp [step,start,a,show ¬ t-1 ≤ 1 by omega,show t-1 < t by omega,j]
  have d : 2*j.val ≤ guess j.val (t-1) := by unfold guess; split <;> omega
  have c : step t (t-1) j = none := by
    have big : ¬ guess j.val (t-1) + (t-1) < t := by dsimp [j] at *; omega
    simp [step,big,show ¬t-1 ≤ 1 by omega]
  have ne : start t (by omega) ≠ j := by simp [start,j,Fin.ext_iff]; omega
  have z : step t 0 (start t (by omega)) = some (start t (by omega)) := by simp [step]
  simp only [bill,z,ite_true,b,ne,ite_false,c,List.length_nil]
  change 1+0+(0+(1+(t-1)+(1+(1+(t-1)+(t+1+0))))) = _
  omega

theorem last_two (pos : 0 < t) (s : S) :
    2*t ≤ bill t rule s [t-1,t-1] := by
  rw [bill]
  cases rule (t-1) s with
  | none => simp; omega
  | some j =>
    simp only [bill]
    cases rule (t-1) j <;> simp <;> omega

theorem prefix_loss {s : S} {e n : Nat} (pos : 0 < t)
    (h : Delay (rule e) s n) (m : Nat) (le : m ≤ n) :
    m*(e+2)+2*t ≤ bill t rule s (List.replicate m e ++ [t-1,t-1]) := by
  induction m generalizing s n with
  | zero => simpa using last_two t rule pos s
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨j,a,d⟩ := h
      have ne : s ≠ j := by
        rintro rfl
        have := unique_delay (rule e) (show Delay (rule e) s (n+1) from ⟨s,a,d⟩) d
        omega
      rw [List.replicate_succ,List.cons_append,bill,a,Nat.succ_mul]
      simp only [ne,ite_false]
      have := ih d (by omega)
      omega

theorem forced {s : S} {e m : Nat} (high : 2 ≤ e)
    (safe : Twice (rule e) e (t+1) s) (small : m*e < t) :
    m*(e+2)+2*t ≤ bill t rule s (List.replicate m e ++ [t-1,t-1]) := by
  obtain ⟨n,h⟩ := must_buy _ _ _ high safe
  apply prefix_loss t rule (by omega) h
  apply Decidable.byContradiction
  intro bad
  exact Nat.not_le_of_gt small (Nat.le_trans (purchase_floor _ _ safe h)
    (Nat.mul_le_mul_right e (show n+1 ≤ m by omega)))

/-- Even an unrestricted deterministic state space cannot lower the uniform
mixed factor below three while preserving the stable guarantee. Compare with
buying immediately after the first hit, obtaining a ratio above 3 − 1/k. -/
theorem sharp_mixed {s : S} (k m : Nat) (pos : 0 < k) (large : 6*k ≤ m)
    (safe : Twice (rule m) m (m*m+2) s) :
    let xs := List.replicate m m ++ [m*m,m*m]
    let early := xs.length + m + (m*m+2)
    3*k*early < k*bill (m*m+1) rule s xs + early := by
  intro xs early
  have a : early = m+2 + m + (m*m+2) := by simp [early,xs]
  have b : m*(m+2)+2*(m*m+1) ≤ bill (m*m+1) rule s xs :=
    forced (m*m+1) rule (by omega) safe (m := m) (by omega)
  rw [Nat.mul_add m,Nat.mul_two] at b
  have c : 3*early ≤ bill (m*m+1) rule s xs + 6*m := by omega
  have u := Nat.mul_le_mul_left k c
  rw [← Nat.mul_assoc,Nat.mul_comm k 3,Nat.mul_add k,← Nat.mul_assoc,Nat.mul_comm k 6] at u
  have h := Nat.mul_le_mul_right m large
  omega

end Paired
end Durability.RetryChoice

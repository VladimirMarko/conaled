import Applications.Durability.RetryBudget

/-! Exact selector capacity when every successful retry has the same
rank. Count changed selector states, including the writes before purchase. -/

namespace Durability.RetryChoice

variable {S : Type} [DecidableEq S] (step : S → Option S) (e B : Nat)

def charged (s : S) : Nat → Nat
  | 0 => 0
  | n+1 => 1+e + match step s with
    | none => B+n
    | some t => (if s = t then 0 else 1) + charged t n

theorem at_purchase {s : S} {n : Nat} (h : Delay step s n) (q : Nat) :
    charged step e B s (n+1+q) = (n+1)*(1+e)+n+B+q := by
  induction n generalizing s with
  | zero =>
    rw [Nat.add_comm 1 q,charged]
    simp [show step s = none from h,Nat.add_assoc]
  | succ n ih =>
    obtain ⟨t,a,b⟩ := h
    have ne : s ≠ t := by
      rintro rfl
      have := unique_delay step (show Delay step s (n+1) from ⟨s,a,b⟩) b
      omega
    rw [Nat.succ_add,charged,a]
    simp only [ne,ite_false,ih b,Nat.succ_mul]
    omega

theorem floor_le_charged (s : S) (n : Nat) :
    floorCost step e B s n ≤ charged step e B s n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [floorCost,charged,Nat.add_comm 1 e]
    cases h : step s with
    | none => exact Nat.le_refl _
    | some t => exact Nat.add_le_add_left (Nat.le_trans (ih t) (Nat.le_add_left ..)) _

def Twice (s : S) :=
  ∀ n, charged step e B s (n+1) ≤ 2*(e+1+optimum e n B)

theorem must_buy {s : S} (high : 2 ≤ e) (g : Twice step e B s) :
    ∃ n, Delay step s n := by
  apply Classical.byContradiction
  intro no
  let n := 2*(e+1+B)
  have lo := (floorCost_lower step e B s n).1 (fun i _ a => no ⟨i,a⟩)
  have hi := Nat.le_trans (floor_le_charged step e B s (n+1)) (g n)
  have u := (optimal e n B).2.2 0 (Nat.zero_le _)
  simp only [buy,Nat.zero_mul] at u
  have := Nat.mul_le_mul_right (n+1) high
  rw [Nat.mul_comm,Nat.succ_mul] at lo
  omega

theorem purchase_floor {s : S} {n t : Nat} (g : Twice step e (t+1) s)
    (h : Delay step s n) : t ≤ (n+1)*e := by
  have u := g n
  rw [← Nat.add_zero (n+1),at_purchase step e _ h] at u
  have a := (optimal e n (t+1)).2.1
  unfold defer at a
  rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul] at u
  rw [Nat.succ_mul]
  omega

theorem memory {s : S} {c t : Nat} (size : HoldsAtMost S c)
    (high : 2 ≤ e) (g : Twice step e (t+1) s) : t ≤ c*e := by
  obtain ⟨n,h⟩ := must_buy step e _ high g
  exact Nat.le_trans (purchase_floor step e g h) (Nat.mul_le_mul_right e (delay_bound step size h))

variable (c t : Nat)

def meter (e : Nat) (i : Fin (c+1)) : Option (Fin (c+1)) :=
  if e ≤ 1 then some i
  else if t ≤ (i.val+1)*e then none
  else if h : i.val < c then some ⟨i.val+1,Nat.succ_lt_succ h⟩ else some i

theorem deadline (e : Nat) (high : 2 ≤ e) (fits : t ≤ (c+1)*e)
    (i : Fin (c+1)) (lo : i.val*e < t) :
    ∃ n, Delay (meter c t e) i n ∧
      (i.val+n)*e < t ∧ t ≤ (i.val+n+1)*e := by
  have a : ¬e ≤ 1 := by omega
  by_cases b : t ≤ (i.val+1)*e
  · exact ⟨0,by simp [Delay,meter,a,b],lo,b⟩
  have h : i.val < c := by
    by_cases eq : i.val = c
    · rw [eq] at b; contradiction
    omega
  let j : Fin (c+1) := ⟨i.val+1,Nat.succ_lt_succ h⟩
  obtain ⟨n,d,l,r⟩ := deadline e high fits j (Nat.lt_of_not_le b)
  have next : meter c t e i = some j := by simp [meter,a,b,h,j]
  refine ⟨n+1,⟨j,next,d⟩,?_⟩
  rw [show i.val+(n+1) = j.val+n by dsimp [j]; omega]
  exact ⟨l,r⟩
termination_by c - i.val
decreasing_by omega

theorem before_purchase {s : S} {n : Nat} (d : Delay step s n) (q : Nat) (h : q ≤ n) :
    charged step e B s q = q*(1+e)+q := by
  induction q generalizing s n with
  | zero => simp [charged]
  | succ q ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,a,b⟩ := d
      have ne : s ≠ t := by
        rintro rfl
        have := unique_delay step (show Delay step s (n+1) from ⟨s,a,b⟩) b
        omega
      rw [charged,a]
      simp only [ne,ite_false,ih b (by omega),Nat.succ_mul]
      omega

theorem threshold {s : S} {n : Nat} (d : Delay step s n)
    (lo : n*e < t) (hi : t ≤ (n+1)*e) : Twice step e (t+1) s := by
  intro q
  have opt := (optimal e q (t+1)).1
  simp only [defer,buy,Nat.zero_mul] at opt
  by_cases small : q < n
  · rw [before_purchase step e _ d _ small]
    have u := Nat.mul_le_mul_right e (show q+1 ≤ n from small)
    rw [Nat.succ_mul] at u
    rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul]
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
  rw [show n+k+1 = n+1+k by omega,at_purchase step e _ d]
  rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul]
  rw [Nat.succ_mul] at hi
  simp only [Nat.add_mul] at opt
  omega

theorem steady {s : S} (h : step s = some s) (q : Nat) :
    charged step e B s q = q*(1+e) := by
  induction q with
  | zero => simp [charged]
  | succ q ih => simp [charged,h,ih,Nat.succ_mul,Nat.add_comm]

theorem sufficient (fits : t ≤ (c+1)*2) (pos : 0 < t) (e : Nat) :
    Twice (meter c t e) e (t+1) 0 := by
  by_cases low : e ≤ 1
  · intro q
    rw [steady _ e _ (show meter c t e 0 = some 0 by simp [meter,low])]
    have h := Nat.mul_le_mul_left (q+1) (show 1+e ≤ 2 by omega)
    have opt := (optimal e q (t+1)).1
    simp only [defer,buy,Nat.zero_mul] at opt
    omega
  have high : 2 ≤ e := by omega
  have room := Nat.le_trans fits (Nat.mul_le_mul_left (c+1) high)
  obtain ⟨n,d,a,b⟩ := deadline c t e high room 0 (by simpa using pos)
  simp only [Fin.val_zero,Nat.zero_add] at a b
  exact threshold _ _ _ d a b

theorem sharp {s : S} (size : HoldsAtMost S c)
    (h : Twice step 2 (t+1) s) : t ≤ c*2 :=
  memory step 2 size (Nat.le_refl _) h

variable (rule : Nat → S → Option S)

/-- Pay a fetch and its excess, then either buy once or pay for a changed
state. The selector sees only the current state and excess. -/
def bill (i : S) : List Nat → Nat
  | [] => 0
  | e::es => 1+e + match rule e i with
    | none => t+1+es.length
    | some j => (if i = j then 0 else 1) + bill j es

theorem bill_replicate (i : S) (x n : Nat) :
    bill t rule i (List.replicate n x) = charged (rule x) x (t+1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,bill,charged]
    cases rule x i <;> simp [ih]

abbrev varying := bill t (meter c t)

def blocks (m : Nat) : Nat → List Nat
  | 0 => []
  | j+1 => blocks m j ++ List.replicate (2^j) (2^(m-j))

theorem blocks_length (m j : Nat) : (blocks m j).length+1 = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [blocks,List.length_append,List.length_replicate,Nat.pow_succ]
    omega

theorem batch (n x : Nat) (i : Fin (c+1)) (h : i.val+n ≤ c)
    (high : 2 ≤ x) (small : (i.val+n)*x < t) (xs : List Nat) :
    varying c t i (List.replicate n x ++ xs) =
      n*(x+2) + varying c t ⟨i.val+n,Nat.lt_succ_of_le h⟩ xs := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have u : ¬ x ≤ 1 := by omega
    have v : ¬ t ≤ (i.val+1)*x := by
      have := Nat.mul_le_mul_right x (show i.val+1 ≤ i.val+(n+1) by omega)
      omega
    have a : i.val < c := by omega
    let j : Fin (c+1) := ⟨i.val+1,Nat.succ_lt_succ a⟩
    have g : meter c t x i = some j := by simp [meter,u,v,a,j]
    have eq : j.val+n = i.val+(n+1) := by dsimp [j]; omega
    have ne : i ≠ j := by simp [Fin.ext_iff,j]
    rw [List.replicate_succ,List.cons_append,varying,bill,g]
    simp only [ne,ite_false,ih j (by omega) (by rw [eq]; exact small),Nat.succ_mul]
    have f : (⟨j.val+n,by omega⟩ : Fin (c+1)) = ⟨i.val+(n+1),by omega⟩ := Fin.ext eq
    rw [f]
    unfold varying
    omega

theorem blocks_cost (m j : Nat) (le : j ≤ m) (xs : List Nat)
    (room : (blocks m j).length ≤ c) (fee : 2^m*2 < t) :
    varying c t 0 (blocks m j ++ xs) =
      j*2^m + (blocks m j).length*2 +
        varying c t ⟨(blocks m j).length,Nat.lt_succ_of_le room⟩ xs := by
  induction j generalizing xs with
  | zero => simp [blocks]
  | succ j ih =>
    have len := blocks_length m j
    have poweq : 2^j * 2^(m-j) = 2^m := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    have high : 2 ≤ 2^(m-j) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m-j by omega)
      exact h
    have small : ((blocks m j).length+2^j)*2^(m-j) < t := by
      have le := Nat.mul_le_mul_right (2^(m-j)) (show (blocks m j).length+2^j ≤ 2^j+2^j by omega)
      rw [Nat.add_mul (2^j),poweq] at le
      omega
    simp only [blocks,List.length_append,List.length_replicate] at room
    simp only [blocks,List.append_assoc,List.length_append,List.length_replicate]
    rw [ih (by omega) _ (by omega),batch _ _ _ _ _ room high small]
    simp only [Nat.succ_mul,Nat.mul_add,poweq,Nat.add_mul]
    omega

theorem blocks_head (m j : Nat) :
    (blocks m (j+1)).head? = some (2^m) := by
  induction j with
  | zero => simp [blocks]
  | succ j ih =>
    rw [blocks,List.head?_append,ih]
    rfl

theorem unbounded (k : Nat) :
    ∃ m, let xs := blocks m m
         let fee := 2^m*2+2
         xs.head? = some (2^m) ∧
         k*(xs.length+2^m+fee) < varying (2^m) (fee-1) 0 xs := by
  let m := 5*k+1
  refine ⟨m,blocks_head _ _,?_⟩
  have len := blocks_length m m
  have cost := blocks_cost (2^m) (2^m*2+1) m m (Nat.le_refl _) [] (by omega) (by omega)
  simp only [List.append_nil,varying,bill,Nat.add_zero] at cost
  have u := Nat.mul_le_mul_left k (show (blocks m m).length+2^m+(2^m*2+2) ≤ 5*2^m by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm k 5] at u
  have eq : m*2^m = 5*k*2^m+2^m := Nat.succ_mul _ _
  change k*((blocks m m).length+2^m+(2^m*2+2)) < varying (2^m) (2^m*2+1) 0 (blocks m m)
  unfold varying
  omega

theorem attainable {m j e : Nat} (h : e ∈ blocks m j) : e < 2^m*2+1 := by
  induction j with
  | zero => simp [blocks] at h
  | succ j ih =>
    rw [blocks,List.mem_append] at h
    rcases h with g|g
    · exact ih g
    have := List.eq_of_mem_replicate g
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m j)
    omega

theorem uniform (e n : Nat) (i : Fin (c+1)) :
    varying c t i (List.replicate n e) = charged (meter c t e) e (t+1) i n :=
  bill_replicate t (meter c t) i e n

end Durability.RetryChoice

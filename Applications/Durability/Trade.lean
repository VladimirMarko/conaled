import Applications.Durability.PairedCredit

/-! Trade between stable and mixed rank guarantees by moving only
the purchase threshold of an exact counter. -/

namespace Durability.RetryChoice.Trade

variable {h t : Nat}

/-- Even an excess of one advances the credit. The fee is still t+1. -/
def step (e : Nat) (i : Fin h) : Option (Fin h) :=
  if lt : i.val+e < h then some ⟨i.val+e,lt⟩ else none

abbrev price (t : Nat) (i : Fin h) := bill t step i

theorem bounds (t cap : Nat) (i : Fin h) (es : List Nat) (ok : ∀ e ∈ es, e ≤ cap) :
    price t i es ≤ 2*es.length + es.sum + (if h ≤ i.val+es.sum then t else 0) ∧
    price t i es + i.val + 1 ≤ 2*es.length + t + h + cap := by
  induction es generalizing i with
  | nil => simp [price,bill]; omega
  | cons e es ih =>
    have bound := ok e (.head _)
    have tail : ∀ x ∈ es, x ≤ cap := fun _ hx => ok _ (.tail _ hx)
    rw [price,bill,List.length_cons,List.sum_cons]
    by_cases lt : i.val+e < h
    · let j : Fin h := ⟨i.val+e,lt⟩
      have eq : step e i = some j := dite_eq_left lt
      have b := ih j tail
      rw [eq]
      simp only [price,j] at b ⊢
      split at b <;> split <;> split <;> omega
    · have eq : step e i = none := dite_eq_right lt
      rw [eq]
      simp only
      split <;> omega

variable {p q : Nat}

private theorem scan {n s c : Nat} (le : p ≤ q) (floor : p*t ≤ q*h)
    (u : c ≤ 2*n+s+(if h ≤ s then t else 0)) :
    p*c ≤ (p+q)*(n+s) := by
  have a := Nat.mul_le_mul_left p u
  have b := Nat.mul_le_mul_right n le
  simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul] at *
  split at a
  next f => have := Nat.mul_le_mul_left q f; omega
  next => rw [Nat.mul_zero] at a; omega

theorem stable (pos : 0 < h) (le : p ≤ q) (floor : p*t ≤ q*h)
    (small : h ≤ t) (e k : Nat) :
    p * price t (⟨0,pos⟩ : Fin h) (List.replicate (k+1) e) ≤
      (p+q)*(e+1 + optimum e k (t+1)) := by
  obtain ⟨u,v⟩ := bounds t e (⟨0,pos⟩ : Fin h) (List.replicate (k+1) e)
    (fun _ he => by simp [List.eq_of_mem_replicate he])
  simp only [List.length_replicate,List.sum_replicate_nat,Nat.zero_add,Nat.add_zero] at u v
  have b := scan le floor u
  have a := Nat.mul_le_mul_left p v
  have d := Nat.mul_le_mul_right (e+1+k+(t+1)) le
  have f := Nat.mul_le_mul_left p small
  simp only [optimum,buy,defer,Nat.zero_mul]
  rw [Nat.succ_mul] at b
  rcases Nat.le_total (k+k*e) (k+0+(t+1)) with r|r
  · rw [Nat.min_eq_left r]; exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.min_eq_right r]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.two_mul] at *; omega

theorem mixed (pos : 0 < h) (floor : q*t ≤ (q+p)*h) (ceil : q*h ≤ p*t+q)
    (es : List Nat) (ok : ∀ e ∈ es, e ≤ t+1) :
    q * price t (⟨0,pos⟩ : Fin h) es ≤ (q+(q+p))*(es.length + min es.sum (t+1)) := by
  obtain ⟨u,v⟩ := bounds t (t+1) (⟨0,pos⟩ : Fin h) es ok
  simp only [Nat.zero_add,Nat.add_zero] at u v
  rcases Nat.le_total es.sum (t+1) with r|r
  · rw [Nat.min_eq_left r]
    exact scan (by omega) floor u
  rw [Nat.min_eq_right r]
  have a := Nat.mul_le_mul_left q v
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.two_mul] at *
  omega

variable {S : Type} [DecidableEq S] (rule : Nat → S → Option S)

private theorem suffix {m e : Nat} {s : S} (pos : 0 < t)
    (later : ∀ n, n < m → ¬Delay (rule e) s n) :
    m*(e+1)+2*t ≤ bill t rule s (List.replicate m e ++ [t-1,t-1]) := by
  induction m generalizing s with
  | zero => simpa using Paired.last_two t rule pos s
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,bill,Nat.succ_mul]
    cases st : rule e s with
    | none => exact False.elim (later 0 (by omega) st)
    | some j =>
      have w := ih (s := j) fun n lt u => later (n+1) (by omega) ⟨j,st,u⟩
      simp only
      omega

theorem forced {m e : Nat} {s : S}
    (safe : ∀ k, p * charged (rule e) e (t+1) s (k+1) ≤
      (p+q)*(e+1 + optimum e k (t+1)))
    (small : q*(m*(1+e)) < p*(t+m)) (le : p ≤ q) :
    m*(e+1)+2*t ≤ bill t rule s (List.replicate m e ++ [t-1,t-1]) := by
  have a := Nat.mul_le_mul_right m le
  rw [Nat.mul_add m,Nat.mul_one,Nat.mul_add q,Nat.mul_add p] at small
  have pos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at small
    omega
  apply suffix rule pos
  intro n lt d
  have b := safe n
  rw [← Nat.add_zero (n+1),at_purchase _ _ _ d] at b
  have up := Nat.mul_le_mul_left (p+q) (Nat.add_le_add_left (optimal e n (t+1)).2.1 (e+1))
  have w := Nat.le_trans b up
  have c := Nat.exists_eq_add_of_le (show n+1 ≤ m from lt)
  obtain ⟨i,rfl⟩ := c
  have r := Nat.mul_le_mul_right i le
  unfold defer at w
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at w small
  omega

private theorem stop31 (es : List Nat) (ok : ∀ e ∈ es, e ≤ 30) :
    22 * price 31 (0 : Fin 21) es ≤ 54 * (es.length + es.sum) := by
  have a := (bounds 31 30 (0 : Fin 21) es ok).1
  cases es with
  | nil => decide
  | cons e es =>
    simp only [List.length_cons,Fin.val_zero] at a ⊢
    split at a <;> omega

theorem worst31 (es : List Nat) (ok : ∀ e ∈ es, e ≤ 30) :
    35 * price 31 (0 : Fin 21) es ≤ 86 * (es.length + min es.sum (es.headD 0 + 32)) := by
  have a := stop31 es ok
  rcases Nat.le_total es.sum (es.headD 0 + 32) with r|r
  · rw [Nat.min_eq_left r]; omega
  rw [Nat.min_eq_right r]
  cases es with
  | nil => decide
  | cons e es =>
    have tail := fun x hx => ok x (.tail e hx)
    have b := (bounds 31 30 (0 : Fin 21) (e::es) ok).2
    simp only [List.length_cons,List.headD_cons,Fin.val_zero,List.sum_cons] at b r ⊢
    have n : 2 ≤ es.length := by
      cases es with
      | nil => simp only [List.sum_nil] at r; omega
      | cons y ys =>
        have := tail y (.head _)
        cases ys with
        | nil => simp at r; omega
        | cons z zs => simp
    by_cases z : e = 0
    · subst e
      have c := (bounds 31 30 (0 : Fin 21) es tail).2
      have zero : step 0 (0 : Fin 21) = some 0 := rfl
      rw [price,bill,zero]
      simp only [ite_true]
      simp only [price,Fin.val_zero] at c
      omega
    omega

/-- Stop immediately when a purchase costs too much. Otherwise a
deterministic policy must either get stuck on repetitions or accept
a late jump. No bound on the state space is used. -/
theorem adversary31 (s : S) :
    ∃ es : List Nat, (∀ e ∈ es, e ≤ 30) ∧ es ≠ [] ∧ es.length ≤ 6 ∧
      86 * (es.length + min es.sum (es.headD 0 + 32)) ≤ 35 * bill 31 rule s es := by
  cases z : rule 0 s with
  | none =>
    refine ⟨[0],by decide,by decide,by decide,?_⟩
    rw [bill,z]
    simp
  | some u =>
    let e := if s = u then 20 else 19
    have range : 19 ≤ e ∧ e ≤ 20 := by unfold e; split <;> omega
    cases mid : rule e u with
    | none =>
      by_cases eq : s = u
      · subst u
        refine ⟨[e],by simp; omega,by simp,by simp,?_⟩
        rw [bill,mid]
        simp [e]
      · refine ⟨[0,e],by simp; omega,by simp,by simp,?_⟩
        rw [bill,z]
        simp only [bill,mid]; simp [eq,e]
    | some v =>
      by_cases stuck : u = v
      · subst v
        refine ⟨[0,e,e,e,e,e],by simp; omega,by simp,by simp,?_⟩
        simp only [bill,z,mid,ite_true,List.length_cons,List.length_nil,List.sum_cons,
          List.sum_nil,List.headD_cons]
        by_cases eq : s = u <;> simp [e,eq]
      have beginning (es : List Nat) :
          bill 31 rule s (0::e::es) = 23 + bill 31 rule v es := by
        simp only [bill,z,mid,stuck,ite_false]
        by_cases eq : s = u <;> simp [e,eq,← Nat.add_assoc]
      cases last : rule 30 v with
      | none =>
        refine ⟨[0,e,30],by simp; omega,by simp,by simp,?_⟩
        rw [beginning,bill,last]
        simp
        omega
      | some w =>
        refine ⟨[0,e,30,30,30],by simp; omega,by simp,by simp,?_⟩
        have lower : 62 ≤ bill 31 rule w [30,30] := Paired.last_two 31 rule (by decide) w
        rw [beginning,bill,last]
        simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.headD_cons]
        omega

theorem thirds (pos : 0 < t) :
    let h := (2*t+2)/3
    (∀ e k, 2 * price t (⟨0,by dsimp [h]; omega⟩ : Fin h) (List.replicate (k+1) e) ≤
      5*(e+1 + optimum e k (t+1))) ∧
    ∀ es : List Nat, (∀ e ∈ es, e < t) →
      3 * price t (⟨0,by dsimp [h]; omega⟩ : Fin h) es ≤ 8*(es.length + min es.sum (t+1)) := by
  intro h
  constructor
  · exact stable (p := 2) (q := 3) _ (by decide) (by dsimp [h]; omega) (by dsimp [h]; omega)
  · intro es ok
    exact mixed (p := 2) (q := 3) _ (by dsimp [h]; omega) (by dsimp [h]; omega) es
      (fun e he => by have := ok e he; omega)

end Durability.RetryChoice.Trade

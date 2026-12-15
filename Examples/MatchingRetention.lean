import Applications.Incremental.Matching.Policy

/-! A separate price model in which the branch controls future cache validity. -/
namespace Examples.MatchingRetention

/-- Nonempty accepted support only. The decision selects next validity. -/
def price (n k : Nat) (warm next : Bool) : Nat :=
  match warm,next with
  | true,true => min (13*k) (8*k + 2*n)
  | true,false => 3*n + 1
  | false,true => 11*n + 1
  | false,false => 3*n

def cost (n : Nat) : Bool → List (Nat × Bool) → Nat
  | _,[] => 0
  | warm,(k,next)::ps => price n k warm next + cost n next ps

structure Rates where
  warm : Nat
  cold : Nat

def Rates.get (r : Rates) (w : Bool) := if w then r.warm else r.cold

def best (n : Nat) : List Nat → Rates
  | [] => ⟨0,0⟩
  | k::ks =>
    let b := best n ks
    let step (w : Bool) := min (price n k w true + b.warm) (price n k w false + b.cold)
    ⟨step true, step false⟩

theorem bellman (n k : Nat) (ks : List Nat) (w : Bool) :
    (best n (k::ks)).get w =
      min (price n k w true + (best n ks).get true)
          (price n k w false + (best n ks).get false) := by
  cases w <;> rfl

theorem optimal (n : Nat) (ks : List Nat) (w : Bool) :
    IsLeast {v | ∃ ps, ps.map Prod.fst = ks ∧ cost n w ps = v} ((best n ks).get w) := by
  induction ks generalizing w with
  | nil =>
    constructor
    · exact ⟨[],rfl,by cases w <;> rfl⟩
    · intro z _
      cases w <;> exact Nat.zero_le _
  | cons k ks ih =>
    rw [bellman]
    constructor
    · cases min_choice (price n k w true + (best n ks).get true)
          (price n k w false + (best n ks).get false) with
      | inl a =>
        obtain ⟨ps,m,h⟩ := (ih true).1
        exact ⟨(k,true)::ps,by simp [m],by rw [a,cost,h]⟩
      | inr a =>
        obtain ⟨ps,m,h⟩ := (ih false).1
        exact ⟨(k,false)::ps,by simp [m],by rw [a,cost,h]⟩
    · rintro _ ⟨(_|⟨⟨j,b⟩,ps⟩),m,rfl⟩
      · contradiction
      · simp only [List.map_cons,List.cons.injEq] at m
        obtain ⟨rfl,h⟩ := m
        have le := Nat.add_le_add_left ((ih b).2 ⟨ps,h,rfl⟩) (price n j w b)
        rw [cost]
        cases b
        · exact (min_le_right _ _).trans le
        · exact (min_le_left _ _).trans le

open Incremental.Matching

private theorem retain_cost {n : Nat} (q : Batch n) :
    price n q.length true true = min (withTrace.cost q true) (withTrace.cost q false) := by
  simp [price,Rate.cost,withTrace]
  omega

private theorem fork :
    (best 64 [15,64]).warm = 385 ∧ (best 64 [15,1]).warm = 208 ∧
    ∀ choice, price 64 15 true choice + (best 64 [64]).get choice > 385 ∨
      price 64 15 true choice + (best 64 [1]).get choice > 208 := by
  decide +kernel

private theorem cold_start :
    (best 64 [1,1,1,1,1]).cold = 757 ∧
    cost 64 false (List.replicate 5 (1,false)) = 960 := by decide +kernel

private theorem attained :
    IsLeast {v | ∃ ps, ps.map Prod.fst = [1,1,1,1,1] ∧ cost 64 false ps = v} 757 := by
  rw [← cold_start.1]
  exact optimal 64 [1,1,1,1,1] false

end Examples.MatchingRetention

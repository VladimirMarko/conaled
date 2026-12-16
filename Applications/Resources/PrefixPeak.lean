import Applications.Incremental.Ordered.Edit

/-! The high point includes both the empty and the full prefix. Both
bounds are needed for the empty segment to act as an identity. -/
namespace Resources.SignedHit
open Incremental.Ordered Sequences.OrderedSummary

@[ext] structure Peak where
  total : ℤ
  high : ℤ
  start : 0 ≤ high
  finish : total ≤ high

instance : One Peak := ⟨⟨0,0,le_rfl,le_rfl⟩⟩

def append (p q : Peak) : Peak where
  total := p.total + q.total
  high := max p.high (p.total + q.high)
  start := le_trans p.start (le_max_left _ _)
  finish := by have := q.finish; omega

instance : Mul Peak := ⟨append⟩

@[simp] theorem total_mul (p q : Peak) : (p*q).total = p.total + q.total := rfl
@[simp] theorem high_mul (p q : Peak) : (p*q).high = max p.high (p.total + q.high) := rfl
@[simp] theorem total_one : (1 : Peak).total = 0 := rfl
@[simp] theorem high_one : (1 : Peak).high = 0 := rfl

instance : Monoid Peak where
  mul_assoc p q r := by ext <;> simp only [total_mul,high_mul] <;> omega
  one_mul p := by ext <;> simp [max_eq_right p.start]
  mul_one p := by ext <;> simp [max_eq_left p.finish]

def weight (a : ℤ) : Peak := ⟨a,max 0 a,le_max_left _ _,le_max_right _ _⟩

theorem total_eq (xs : List ℤ) : (summary weight xs).total = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,summary_append,summary_singleton]
    simp [ih,weight]

theorem upper (xs : List ℤ) (j : Nat) : (xs.take j).sum ≤ (summary weight xs).high := by
  have e := congrArg (summary weight) (List.take_append_drop j xs)
  rw [← e,summary_append,high_mul]
  exact le_trans (by rw [←total_eq]; exact Peak.finish _) (le_max_left _ _)

theorem attained (xs : List ℤ) :
    ∃ j ≤ xs.length, (xs.take j).sum = (summary weight xs).high := by
  induction xs with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,b,e⟩ := ih
    have h := (summary weight xs).start
    rw [show x::xs = [x] ++ xs from rfl,summary_append,summary_singleton]
    simp only [List.singleton_append,high_mul,weight]
    by_cases pos : 0 ≤ x + (summary weight xs).high
    · exact ⟨j+1,by simpa using b,by simp [e];omega⟩
    · exact ⟨0,by omega,by simp;omega⟩

abbrev Tree := Segment ℤ Peak

structure Answer where
  steps : Nat
  amount : ℤ
  cost : Nat
  deriving Repr

def seek : Tree → ℤ → Answer
  | .empty,_ => ⟨0,0,1⟩
  | .leaf _ m,_ => ⟨1,m.total,2⟩
  | .node _ _ l r,t =>
    if t ≤ l.effect.high then
      let z := seek l t
      {z with cost := z.cost+3}
    else
      let k := l.effect.total
      let z := seek r (t-k)
      ⟨l.size+z.steps,k+z.amount,z.cost+8⟩

/-- Either exhaust the sequence or reach the target, with every earlier sum strictly short. -/
def Fits (xs : List ℤ) (t : ℤ) (z : Answer) :=
  z.steps ≤ xs.length ∧ z.amount = (xs.take z.steps).sum ∧
  (z.steps = xs.length ∨ t ≤ z.amount) ∧
  ∀ j < z.steps, (xs.take j).sum < t

variable {u : Tree} {xs : List ℤ}

theorem seek_spec (h : Segment.Represents weight u xs) {t : ℤ} (pos : 0 < t) :
    Fits xs t (seek u t) ∧ (seek u t).cost ≤ 8*u.height := by
  induction h generalizing t with
  | empty => simp [seek,Fits,Segment.height]
  | leaf a =>
    simp [seek,Fits,Segment.height,weight]
    omega
  | @join l r xs ys hl hr il ir =>
    have e : l.effect.total = xs.sum := hl.effect_eq ▸ total_eq xs
    have hit (j : Nat) : (xs.take j).sum ≤ l.effect.high := by rw [hl.effect_eq]; exact upper _ _
    have last_le := l.effect.finish
    simp only [Segment.join,seek,e,hl.size_eq,Segment.height]
    split
    · rename_i ok
      obtain ⟨⟨bound,eq,last,prior⟩,c⟩ := il pos
      refine ⟨⟨Nat.le_trans bound (by simp),?_,.inr ?_,?_⟩,by dsimp;omega⟩
      · rw [List.take_append_of_le_length bound];exact eq
      · rcases last with h|h
        · obtain ⟨j,b,atMax⟩ := attained xs
          rw [← hl.effect_eq] at atMax
          by_cases lt : j < xs.length
          · have := prior j (by omega)
            omega
          · rw [eq,h,show xs.length = j by omega,atMax]
            exact ok
        · exact h
      · intro j hj
        rw [List.take_append_of_le_length (hj.le.trans bound)]
        exact prior j hj
    · rename_i no
      obtain ⟨⟨bound,eq,last,prior⟩,c⟩ := ir (t := t-xs.sum) (by omega)
      simp only [Fits,List.length_append]
      refine ⟨⟨by omega,?_,by omega,?_⟩,by omega⟩
      · rw [List.take_append,List.take_of_length_le (by omega),List.sum_append]
        simp [eq]
      · intro j hj
        by_cases small : j ≤ xs.length
        · rw [List.take_append_of_le_length small]
          have := hit j
          omega
        · rw [List.take_append,List.take_of_length_le (by omega),List.sum_append]
          have h := prior (j-xs.length) (by omega)
          omega

theorem Fits.unique {t : ℤ} {z y : Answer} (h : Fits xs t z) (k : Fits xs t y) :
    (z.steps,z.amount) = (y.steps,y.amount) := by
  obtain ⟨hz,ez,dz,pz⟩ := h
  obtain ⟨hy,ey,dy,py⟩ := k
  rcases lt_trichotomy z.steps y.steps with lt|eq|gt
  · have := py _ lt
    omega
  · simp [ez,ey,eq]
  · have := pz _ gt
    omega

end Resources.SignedHit

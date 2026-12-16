/-! Switch representations after accumulating one conversion fee in missed savings. -/
set_option autoImplicit false
set_option warningAsError true

namespace Incremental.Reach
namespace Turn

structure Meter where
  indexed : Bool
  spent : Nat

def Meter.tick (s : Meter) (c r : Nat) : Meter :=
  if c ≤ s.spent+r then ⟨!s.indexed,0⟩ else ⟨s.indexed,s.spent+r⟩

def Meter.reserve (s : Meter) (c : Nat) (other : Bool) : Nat :=
  if s.indexed = other then 4*s.spent else 3*c-s.spent

def move (c : Nat) (x y : Bool) := if x = y then 0 else c

theorem tick_le {s : Meter} {c r : Nat} (safe : s.spent < c) (small : r ≤ c)
    (b : Bool) :
    let t := s.tick c r
    t.spent < c ∧ r + move c s.indexed t.indexed + t.reserve c b ≤
      5*(if s.indexed = b then r else 0) + s.reserve c b := by
  rcases s with ⟨i,e⟩
  change e < c at safe
  cases i <;> cases b <;> simp only [Meter.tick] <;> split <;>
    simp [move,Meter.reserve] <;> omega

theorem move_le {s : Meter} {c : Nat} (safe : s.spent < c) (b d : Bool) :
    s.reserve c d ≤ s.reserve c b + 3 * move c b d := by
  rcases s with ⟨i,e⟩
  change e < c at safe
  cases i <;> cases b <;> cases d <;> simp [Meter.reserve,move] <;> omega

abbrev Bill := Bool → Nat

def loss (p : Bill) (b : Bool) := p b - p (!b)

def charge (c : Nat) (s : Meter) : List Bill → Nat
  | [] => 0
  | p::ps =>
    let r := loss p s.indexed
    let t := s.tick c r
    r + move c s.indexed t.indexed + charge c t ps

def best (c : Nat) (b : Bool) : List Bill → Nat
  | [] => 0
  | p::ps =>
    loss p b + min (best c b ps) (c + best c (!b) ps)

theorem compete (c : Nat) (s : Meter) (b : Bool) (ps : List Bill)
    (safe : s.spent < c) (bounded : ∀ p ∈ ps, ∀ i, loss p i ≤ c) :
    charge c s ps ≤ 5 * best c b ps + s.reserve c b := by
  induction ps generalizing s b with
  | nil => simp [charge]
  | cons p ps ih =>
    let t := s.tick c (loss p s.indexed)
    obtain ⟨small,le⟩ := tick_le safe (bounded p (by simp) s.indexed) b
    have bound : ∀ q ∈ ps, ∀ i, loss q i ≤ c := fun q h => bounded q (by simp [h])
    have g : (if s.indexed = b then loss p s.indexed else 0) ≤ loss p b := by
      split
      · next h => exact h ▸ Nat.le_refl _
      · exact Nat.zero_le _
    have h := ih t b small bound
    have k := ih t (!b) small bound
    have m := move_le small b (!b)
    rw [show move c b (!b) = c by cases b <;> simp [move]] at m
    rw [charge,best]
    unfold t at *
    omega

def table (c : Nat) : List Bill → Nat × Nat
  | [] => (0,0)
  | p::ps =>
    let (x,y) := table c ps
    (loss p false + min x (c+y),loss p true + min y (c+x))

theorem table_eq (c : Nat) (ps : List Bill) :
    table c ps = (best c false ps,best c true ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [table,best,ih]

def optimum (c : Nat) (ps : List Bill) :=
  let t := table c ps
  min t.1 (c+t.2)

theorem bound (c : Nat) (pos : 0 < c) (ps : List Bill)
    (bounded : ∀ p ∈ ps, ∀ i, loss p i ≤ c) :
    charge c ⟨false,0⟩ ps ≤ 5 * optimum c ps := by
  have l := compete c ⟨false,0⟩ false ps pos bounded
  have r := compete c ⟨false,0⟩ true ps pos bounded
  simp only [optimum,table_eq]
  simp [Meter.reserve] at l r
  omega

end Turn
end Incremental.Reach

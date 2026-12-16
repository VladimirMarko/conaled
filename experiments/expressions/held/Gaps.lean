import Pulls
import Installed

namespace CounterZip
open Projects.P_Twin Progress Pulls

set_option autoImplicit false
set_option warningAsError true

abbrev State := Nat × Nat

def counter : Coalgebra State Nat := mapCoalgebra PairCheck.total user_step

def side (p : Nat) : Producer State Nat :=
  filterProducer (fun x => x % p == 0) counter

theorem tick (i : Nat) : counter (user_halves i) = (i, user_halves (i+1)) := by
  unfold counter mapCoalgebra
  rw [user_square]
  change (i/2 + (i+1)/2, _) = _
  congr 1
  omega

theorem hit (p i : Nat) :
    Evaluates (side p) (user_halves (p*i)) (p*i, user_halves (p*i+1)) 1 :=
  .done (by simp [side, filterProducer, tick]; rfl)

theorem gap (p i j k : Nat) (lower : 0 < j) (eq : j+k = p) :
    Evaluates (side p) (user_halves (p*i+j))
      (p*(i+1), user_halves (p*(i+1)+1)) (k+1) := by
  induction k generalizing j with
  | zero =>
    rw [show p*i+j = p*(i+1) by rw [Nat.mul_succ]; omega]
    exact hit _ _
  | succ k ih =>
    refine .next ?_ (ih (j+1) (by omega) (by omega))
    have lt : j < p := by omega
    simp [side, filterProducer, tick, Nat.mod_eq_of_lt lt,
      Nat.ne_of_gt lower, Nat.add_assoc]

abbrev Place := Cursor State State Nat

def start : Place := ⟨user_start,user_start,none⟩

def afterPair (p q i : Nat) : Place :=
  ⟨user_halves (p*i+1), user_halves (q*i+1), none⟩

def answer (p q i : Nat) := (p*i,q*i)

def program (p q : Nat) := pair (side p) (side q)

theorem interval (p q i : Nat) (hp : 0 < p) (hq : 0 < q) :
    Evaluates (program p q) (afterPair p q i)
      (answer p q (i+1), afterPair p q (i+1)) (p+q) := by
  have one (x : Nat) (hx : 0 < x) : Evaluates (side x) (user_halves (x*i+1))
      (x*(i+1), user_halves (x*(i+1)+1)) x := by
    have h := gap x i 1 (x-1) (by decide) (by omega)
    rwa [Nat.sub_add_cancel hx] at h
  exact pair_next (one p hp) (one q hq)

theorem more (p q i n : Nat) (hp : 0 < p) (hq : 0 < q) :
    Delivers (program p q) (afterPair p q i)
      ((List.range' (i+1) n).map (answer p q)) (afterPair p q (i+n)) ((p+q)*n) := by
  induction n generalizing i with
  | zero => simp [Delivers.nil]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, Nat.mul_succ, Nat.add_comm (_ * n),
      show i+n.succ = i+1+n by omega]
    exact .cons (interval p q i hp hq) (ih (i+1))

theorem delivers (p q n : Nat) (hp : 0 < p) (hq : 0 < q) :
    Delivers (program p q) start ((List.range (n+1)).map (answer p q))
      (afterPair p q n) (2+(p+q)*n) := by
  have h := pair_next (hit p 0) (hit q 0)
  have tail := more p q 0 n hp hq
  rw [Nat.zero_add n] at tail
  rw [List.range_eq_range', List.range'_succ, List.map_cons]
  refine .cons (t := afterPair p q 0) (k := 2) ?_ tail
  simp only [Nat.mul_zero] at h
  unfold start answer afterPair
  simp only [Nat.mul_zero]
  exact h

theorem exact_history (p q n : Nat) (hp : 0 < p) (hq : 0 < q)
    (ns : List Nat) (budget : ns.sum = 2+(p+q)*n) :
    ns.foldl (resume (program p q)) ([], start) =
      ((List.range (n+1)).map (answer p q), afterPair p q n) := by
  rw [history, budget]
  exact complete (delivers p q n hp hq)

theorem productive (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Productive (program p q) start := by
  intro n
  cases n with
  | zero => exact ⟨[], start, 0, rfl, .nil _⟩
  | succ n => exact ⟨_, _, _, by simp, delivers p q n hp hq⟩

end CounterZip

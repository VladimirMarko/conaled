import Applications.Incremental.Matching.PairCount

/-! Compile the grouped-width threshold into the exits of a validation block. -/
namespace Incremental.Matching.Delay.Block
variable {b : Nat} [NeZero b]

structure Code (b : Nat) where
  bound : Nat
  inclusive : Fin b → Bool

def compile (b t : Nat) : Code b := ⟨t / b,fun i => decide (i.val ≤ t % b)⟩

def exit (code : Code b) (p : Fin b) (count : Nat) : Bool :=
  if code.inclusive p then decide (count ≤ code.bound) else decide (count < code.bound)

theorem branch (t : Nat) (i : Fin b) (c : Nat) :
    exit (compile b t) i c = decide (b*c+i.val ≤ t) := by
  have h := Nat.mod_add_div t b
  have lt := Nat.mod_lt t (NeZero.pos b)
  have above : t/b < c → t < b*c := fun h =>
    (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mp h |>.trans_eq (Nat.mul_comm _ _)
  have below : c < t/b → b*c+i.val < t := by
    intro hc
    have m := Nat.mul_le_mul_left b hc
    rw [Nat.mul_succ] at m
    omega
  apply Bool.eq_iff_iff.mpr
  unfold exit
  split_ifs <;> simp only [decide_eq_true_eq] <;> simp only [compile,decide_eq_true_eq] at * <;>
    rcases lt_trichotomy c (t/b) with hc|hc|hc
  all_goals first | subst c;omega | have := above hc;omega | have := below hc;omega

variable {α : Type}
def run (code : Code b) (test : α → Bool) :
    Fin b → Nat → List α → Option Bool × Nat
  | i,c,[] => (some (exit code i c),c)
  | i,c,a::xs =>
    if test a then
      if h : i.val+1 < b then run code test ⟨_,h⟩ c xs
      else run code test 0 (c+1) xs
    else (none,c)

def passed (test : α → Bool) (xs : List α) :=
  Pairs.visits test xs - if xs.all test then 0 else 1

theorem run_spec (t : Nat) (test : α → Bool) (xs : List α) (i : Fin b) (c : Nat) :
    run (compile b t) test i c xs =
      (if xs.all test then some (decide (b*c+i.val+xs.length ≤ t)) else none,
      (b*c+i.val+passed test xs)/b) := by
  have eq (c : Nat) (i : Fin b) : (b*c+i.val)/b = c := by
    rw [Nat.mul_add_div (NeZero.pos b),Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  induction xs generalizing i c with
  | nil => simp [run,branch,passed,Pairs.visits,eq]
  | cons a xs ih =>
    cases r : test a
    · simp [run,passed,Pairs.visits,r,eq]
    · have go : passed test (a::xs) = passed test xs + 1 := by
        have pos : xs.all test = false → 0 < Pairs.visits test xs := by
          cases xs <;> simp [Pairs.visits]
          split <;> omega
        simp only [passed,List.all_cons,Pairs.visits,r,Bool.true_and,ite_true]
        cases hx : xs.all test <;> simp [hx] at *; omega
      simp only [run,r,ite_true,List.all_cons,Bool.true_and,List.length_cons,go]
      split
      · rw [ih];simp only [Nat.add_assoc,Nat.add_comm 1]
      · have bound : i.val + 1 = b := by omega
        rw [ih,show b*(c+1) = b*c + (i.val+1) by rw [Nat.mul_succ,bound]]
        simp only [Fin.val_zero,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]

inductive Jump (b : Nat) where
  | again
  | forward (index : Fin b)

inductive ExitTest where
  | inclusive
  | strict

/-- One validation site with two static continuations. Rejecting
a key returns immediately at every site. -/
structure Site (b : Nat) where
  done : ExitTest
  ok : Jump b

def emit (code : Code b) (i : Fin b) : Site b :=
  ⟨if code.inclusive i then .inclusive else .strict,
   if h : i.val+1 < b then .forward ⟨_,h⟩ else .again⟩

def execute (program : Fin b → Site b) (bound : Nat) (test : α → Bool) :
    Fin b → Nat → List α → Option Bool × Nat
  | i,c,[] =>
    let a := match (program i).done with
      | .inclusive => decide (c ≤ bound)
      | .strict => decide (c < bound)
    (some a,c)
  | i,c,x::xs =>
    if test x then
      match (program i).ok with
      | .forward j => execute program bound test j c xs
      | .again => execute program bound test 0 (c+1) xs
    else (none,c)

theorem execute_eq (code : Code b) (test : α → Bool) (xs : List α) (i : Fin b) (c : Nat) :
    execute (emit code) code.bound test i c xs = run code test i c xs := by
  induction xs generalizing i c with
  | nil => cases h : code.inclusive i <;> simp [execute,emit,run,exit,h]
  | cons x xs ih =>
    by_cases h : i.val + 1 < b <;> simp [emit,execute,run,h,ih]

variable {n : Nat}
def step (code : Code b) (e : Expr) (d : Device n) (q : Batch n) : Device n × Output :=
  let answer := if q.isEmpty then some true else (execute (emit code) code.bound (Pairs.validKey d) 0 0 q).1
  let choose : Pick n := fun _ _ => if answer.getD true then .compact else .scan
  finishStep e choose d d.scratch q answer.isSome

theorem step_eq (b : Nat) [NeZero b] (t : Nat) (e : Expr) (d : Device n) (q : Batch n) :
    step (compile b t) e d q = receive e t d (pack q) := by
  unfold step
  by_cases empty : q.isEmpty
  · have h := List.isEmpty_iff.mp empty
    subst q
    rfl
  rw [ite_eq_right empty]
  rw [execute_eq,run_spec]
  change _ = finishStep e (fromSize t q.length) d d.scratch q (q.all (Pairs.validKey d))
  cases hv : q.all (Pairs.validKey d) <;> simp [finishStep]; exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩

def process (code : Code b) (e : Expr) (d : Device n) :
    List (Batch n) → Device n × List Output
  | [] => (d,[])
  | q::qs =>
    let z := step code e d q
    let v := process code e z.1 qs
    (v.1,z.2::v.2)

theorem process_eq (b : Nat) [NeZero b] (t : Nat) (e : Expr) (d : Device n)
    (qs : List (Batch n)) :
    process (compile b t) e d qs = stream e t d (qs.map pack) := by
  induction qs generalizing d with
  | nil => rfl
  | cons q qs ih => simp only [process,step_eq,List.map_cons,stream,ih]

theorem counted (s : Slots n) (ps : List (Batch n)) :
    (Pairs.sendGroups s ps).map pack = encode s ps := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [Pairs.sendGroups,encode,List.map_cons,produce_eq,ih]

theorem delivered (b : Nat) [NeZero b] {x : World n} {d : Device n} (h : Correct x d)
    (ps : List (Batch n)) :
    let v := process (compile b (3*n/4)) (lower cross) d (Pairs.sendGroups d.scratch ps)
    Correct (ps.foldl submit x) v.1 ∧ v.2 = oracle x ps := by
  rw [process_eq,counted]
  exact stream_ok h (covers_encode h.2.1 ps) _

theorem incurred (b : Nat) [NeZero b] (t : Nat) (test : α → Bool) (q : List α) :
    b * (run (compile b t) test 0 0 q).2 ≤ Pairs.visits test q := by
  rw [run_spec]
  simpa [passed] using (Nat.mul_div_le (passed test q) b).trans
    (show passed test q ≤ Pairs.visits test q from Nat.sub_le _ _)

theorem overhead (b : Nat) [NeZero b] (t : Nat) (test : α → Bool) (xs : List α)
    (raw : Nat) (h : xs.length ≤ raw) :
    let checked := Pairs.visits test xs
    16*b * (run (compile b t) test 0 0 xs).2 ≤ 9*raw+xs.length+6*checked := by
  have h₁ := incurred b t test xs
  have h₂ := (Pairs.audit_spec test xs).2.2.1
  rw [Nat.mul_assoc]
  omega

end Incremental.Matching.Delay.Block

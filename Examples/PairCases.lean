import Applications.Durability.NarrowPair
import Examples.SlotCases

/-! Retain two publications across a rollback, or make the old owner stale. -/
namespace Durability.Narrow.Ownership

def base (n : Nat) : Duo (n+1) := ⟨⟨0,left.disk,.idle⟩,.idle⟩

def twoDrafts (n : Nat) :=
  ([(false,.hold),(false,.rollback left.disk),(true,.hold)] :
    List (Bool × Service.Action)).foldl Duo.step (base n)

def installing := (twoDrafts 1).step (true,.decide)
def applied := installing.step (true,.install)
def done := applied.step (true,.restart)
def closedPair := (done.step (false,.decide)).step (false,.restart)
def freed := closedPair.step (false,.clear)

private theorem base_ok (n : Nat) : (base n).Safe := by
  constructor <;> simp [Duo.Fits,base,Job.owner?,Duo.busy]

private theorem pair_ok (n : Nat) : (twoDrafts n).Safe :=
  (base_ok n).history _

private theorem interrupted (xs : List (Bool × Service.Action)) (no : (false,.restart) ∉ xs) :
    (xs.foldl Duo.step applied.swap).applyHere .restart = done.swap := by
  have h : applied.Safe := ((pair_ok 1).step (true,.decide)).step (true,.install)
  exact h.swap.frozen (by decide +kernel) xs no

private theorem checks :
    (twoDrafts 1).restore left.disk = none ∧
    applied.step (false,.decide) = applied ∧
    applied.focus.poll = none ∧ applied.swap.focus.poll = none ∧
    done.swap.focus.poll = some .switched ∧ done.restore left.disk = none ∧
    closedPair.focus.poll = some .stale ∧ closedPair.swap.focus.poll = some .switched ∧
    freed.restore left.disk = some ⟨⟨0,left.disk,.idle⟩,.ready 1 .switched⟩ := by
  decide +kernel

def replied := ((base 2).applyHere .hold |>.applyHere .decide).applyHere .restart
def replaced := replied.applyHere (.rollback left.disk)
def both := ((replaced.step (true,.hold)).step (true,.decide)).step (true,.restart)
def third := both.applyHere (.rollback left.disk)

private theorem simultaneous :
    replied.swap.submit = none ∧ replied.restore left.disk = some replaced ∧
    replaced.focus.poll = some .switched ∧ replaced.focus.selected = 1 ∧
    replaced.focus.disk = left.disk ∧ both.focus.poll = some .switched ∧
    both.swap.focus.poll = some .switched ∧ third.focus.selected = 2 ∧
    third.focus.disk = left.disk ∧ third.focus.poll = some .switched ∧
    third.swap.focus.poll = some .switched := by
  decide +kernel

private theorem retained (xs : List (Bool × Service.Action)) (keep : (false,.clear) ∉ xs) :
    (xs.foldl Duo.step third).focus.poll = some .switched := by
  have h : third.focus.job = .ready 0 .switched := by decide +kernel
  simp [Slot.poll,Duo.receipt h xs keep]

private theorem phase :
    applied.pool = done.pool ∧ applied.swap.focus.poll ≠ done.swap.focus.poll ∧
    applied.step (false,.decide) = applied ∧ done.step (false,.decide) ≠ done := by
  decide +kernel

private theorem reflected (xs : List (Bool × Service.Action)) :
    (xs.foldl Duo.step applied).swap =
      (xs.map (fun c => (!c.1,c.2))).foldl Duo.step applied.swap :=
  Duo.mirror_history _ _

private theorem locate (x y : Option (Fin 50000)) :
    ([0,1,2] : List (Fin 50000)).find? (fun j => !decide (x = some j ∨ y = some j)) =
    (List.finRange 50000).find? (fun j => !decide (x = some j ∨ y = some j)) :=
  Duo.first x y

private theorem unblocked :
    let w := closedPair
    let z := w.applyHere .clear
    z.focus.job = .idle ∧ z.other = w.other ∧ z.pool.held[0] = false ∧ z.restore left.disk ≠ none := by
  have h : closedPair.Safe := (((((pair_ok 1).step (true,.decide)).step (true,.install)).step
    (true,.restart)).step (false,.decide)).step (false,.restart)
  exact h.release (i := 0) (a := .stale) (by decide +kernel) (by decide +kernel) _

private theorem next_answer {s : Duo 2} (h : s.Safe) {t : Ticket}
    (p : s.focus.job = .pending 0 t) (openSlot : Duo.busy s.other = false)
    (k : s.focus.selected = 1) :
    let z := (s.applyHere .decide).applyHere .restart
    z.focus.poll = some .stale ∧ z.focus.disk = s.focus.disk ∧ z.other = s.other := by
  simpa [k] using (h.decision p openSlot).2

private theorem hold_again (s : Duo 3) (taken : s.other.owner? = some s.focus.selected) :
    s.submit = none := by
  cases e : s.submit with
  | none => rfl
  | some z => exact False.elim (((Duo.admission s).mp ⟨z,e⟩).2.2.1 taken)

private theorem both_busy {s : Duo 2} (x : s.focus.job.owner? = some 1)
    (y : s.other.owner? = some 0) (d : Disk) : s.restore d = none := by
  refine (Duo.stalled _ _).mpr (.inr (.inr ?_))
  intro i
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl|rfl <;> simp [x,y]

private theorem first_free {s : Duo 3} (x : Duo.busy s.focus.job = false)
    (y : Duo.busy s.other = false) (d : Disk) :
    (s.restore d).map Duo.pool = s.pool.restore d := Duo.projected s d x y

private theorem large :
    let s : Duo 50000 := ⟨⟨49999,left.disk,.ready 0 .stale⟩,.ready 1 .switched⟩
    s.restore right.disk = some ⟨⟨2,right.disk,.ready 0 .stale⟩,.ready 1 .switched⟩ := by
  decide +kernel

end Durability.Narrow.Ownership

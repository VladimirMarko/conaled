import Applications.Resources.EditedFirstHit

/-! Compare the retained prefix with checking just the previous stop.
Both policies support the same edits and skip the same scans. -/
open Dijkstra.Store
namespace Resources.FirstHitScan.Edited
open MeasuredLoop Retained
variable {n : Nat}

def cutCharge (l k : Nat) := if l < k then 1 + 2*l else 0

def updateCost (i : Nat) (s : Session n) (d : Edit n) (z : Session n) :=
  let control := match d with
    | .threshold _ => 2
    | .set _ _ => 9
  control + cutCharge (limit i s.width d) s.width +
    (if bypass i s.result.steps d then 0 else 1 + z.result.cost) + 2

def initialCost (i a : Nat) (x : Input n) := 1 + 1 + (start i a x).result.cost + 2

structure Stop (n : Nat) where
  input : Input n
  out : Nat × Nat

def forget (s : Session n) : Stop n := ⟨s.input,s.result.out⟩

def ignoreEdit (i endPos : Nat) : Edit n → Bool
  | .threshold _ => false
  | .set j _ => decide (j.val < i ∨ endPos ≤ j.val)

def lightweight (i a : Nat) (s : Stop n) (d : Edit n) : Stop n × Nat :=
  let x := applyEdit s.input d
  let fixed := match d with
    | .threshold _ => 1
    | .set _ _ => 4
  if ignoreEdit i s.out.1 d then (⟨x,s.out⟩,fixed+2)
  else
    let r := native n (read x.rows) (i,(a,x.threshold))
    (⟨x,r.1⟩,fixed+r.2+2)

theorem skip_eq {i a : Nat} {x : Input n} {s : Session n} (h : Good i a x s)
    (d : Edit n) :
    ignoreEdit i s.result.out.1 d = bypass i s.result.steps d := by
  have hi := Nat.le_trans (Nat.le_add_right _ _) h.bound
  have e := congrArg Prod.fst (source_correct h.ran hi).1.2.1
  change s.result.out.1 = i+s.result.steps at e
  rw [e]
  cases d <;> rfl

theorem cheaper {i a : Nat} {x : Input n} {s : Session n} (h : Good i a x s)
    (d : Edit n) :
    let y := process i a s d
    let z := lightweight i a (forget s) d
    z.1 = forget y ∧ z.2 < updateCost i s d y := by
  intro y z
  have u := process_good h d
  have step := native_of_steps u.ran
  have c := charge (i := i) (a := a) s d
  have t := skip_eq h d
  have data : y.input = applyEdit s.input d := by rw [h.data];exact u.data
  simp only [z,lightweight,forget,t]
  split
  · rename_i skip
    have e := (off_path_eq i a s d skip).1
    constructor
    · rw [data,show y.result.out = s.result.out from e]
    · simp only [updateCost,skip,ite_true]
      cases d <;> simp <;> omega
  · rename_i active
    rw [h.data,step]
    constructor
    · rw [u.data]
    · simp only [active,updateCost] at c ⊢
      unfold y
      rw [c]
      cases d <;> simp <;> omega

def first (i a : Nat) (x : Input n) : Stop n × Nat :=
  let t := native n (read x.rows) (i,(a,x.threshold))
  (⟨x,t.1⟩,t.2+2)

theorem init_cheaper {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) :
    (first i a x).1 = forget (start i a x) ∧ (first i a x).2 < initialCost i a x := by
  have cert := native_of_steps (start_good hi a x).ran
  have cost := initialization_bill (read x.rows) (n-i) i a x.threshold
  simp only [first,cert]
  refine ⟨rfl,?_⟩
  simp only [initialCost,start,resume,initialCache] at cost ⊢
  omega

def liteRun (i a : Nat) : Stop n → List (Edit n) → Stop n × Nat
  | s, [] => (s,0)
  | s, d::ds =>
    let u := lightweight i a s d
    let v := liteRun i a u.1 ds
    (v.1, u.2+v.2)

def bills (i a : Nat) : Session n → List (Edit n) → Nat
  | _, [] => 0
  | s, d::ds =>
    let y := process i a s d
    updateCost i s d y + bills i a y ds

theorem cheaper_history {i a : Nat} {x : Input n} {s : Session n} (h : Good i a x s)
    (ds : List (Edit n)) :
    let z := liteRun i a (forget s) ds
    z.1 = forget (ds.foldl (process i a) s) ∧ z.2 + ds.length ≤ bills i a s ds := by
  induction ds generalizing s x with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons d ds ih =>
    obtain ⟨e,p⟩ := cheaper h d
    obtain ⟨u,t⟩ := ih (process_good h d)
    simp only [liteRun,e,bills,List.foldl_cons,List.length_cons]
    exact ⟨u,by omega⟩

theorem lower_bill {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) (ds : List (Edit n)) :
    let u := first i a x
    let r := liteRun i a u.1 ds
    r.1.out = meaning i a (ds.foldl applyEdit x) ∧
    u.2+r.2+ds.length < initialCost i a x + bills i a (start i a x) ds := by
  obtain ⟨e,lt⟩ := init_cheaper hi a x
  obtain ⟨ok,le⟩ := cheaper_history (start_good hi a x) ds
  simp only [e,ok]
  exact ⟨(laws hi a).observe _ _ (play_good hi a x ds),by omega⟩

/-- The prefix list serves only as a proof witness for the smaller state. -/
def Projects (i a : Nat) (x : Input n) (z : Stop n) :=
  ∃ s, Good i a x s ∧ forget s = z

def stops (n i a : Nat) : Incremental.Stateful.Ops (changes n)
    (Incremental.replacement (Nat × Nat)) where
  State := Stop n
  init x := (first i a x).1
  observe z := z.out
  repair z d :=
    let u := (lightweight i a z d).1
    (u,u.out)

theorem stop_laws {i : Nat} (hi : i ≤ n) (a : Nat) :
    Incremental.Stateful.Laws (meaning i a) (stops n i a) (Projects i a) where
  init x := ⟨_,start_good hi a x,(init_cheaper hi a x).1.symm⟩
  repair x z d h := by
    obtain ⟨s,g,rfl⟩ := h
    exact ⟨_,process_good g d,(cheaper g d).1.symm⟩
  observe x z h := by
    obtain ⟨s,g,rfl⟩ := h
    exact (laws hi a).observe x s g
  boundary _ _ _ _ := rfl

end Resources.FirstHitScan.Edited

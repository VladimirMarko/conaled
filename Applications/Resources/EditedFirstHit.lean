import Applications.Resources.RetainedFirstHit
import Applications.Dijkstra.Store

/-! Point assignment cuts a dependent prefix cache even on an output hit.
Transport the measured run across reads outside its visited interval. -/
open Dijkstra.Store
namespace Resources.FirstHitScan.Edited
open MeasuredLoop Retained
variable {n : Nat}

abbrev Rows (n : Nat) := Store n Nat

structure Input (n : Nat) where
  rows : Rows n
  threshold : Nat

inductive Edit (n : Nat)
  | threshold (t : Nat)
  | set (j : Fin n) (a : Nat)
  deriving Repr

def applyEdit (x : Input n) : Edit n → Input n
  | .threshold t => ⟨x.rows,t⟩
  | .set j v => ⟨write x.rows j v,x.threshold⟩

def read (v : Rows n) : Nat → Nat := finiteRead (lookup v)

theorem away (v : Rows n) (p : Fin n) (w : Nat) {j : Nat} (h : j ≠ p.val) :
    read (write v p w) j = read v j := by
  simp [read,finiteRead,lookup_write,Fin.ext_iff,Ne.symm h]

theorem transport {r q : Nat → Nat} {k : Nat} {x y : State}
    (h : Steps (done n) (step r) k x y)
    (same : ∀ j, x.1 ≤ j → j < x.1+k → q j = r j) :
    Steps (done n) (step q) k x y := by
  induction h with
  | stop hp => exact .stop hp
  | @step k x y hp _ ih =>
    apply Steps.step hp
    have eq := same x.1 le_rfl (by omega)
    have sub : ∀ j, (step r x).1 ≤ j → j < (step r x).1+k → q j = r j := by
      simp only [step]
      intro j lo hi
      exact same j (by omega) (by omega)
    simpa only [step,eq] using ih sub

theorem retain {r q : Nat → Nat} {i a : Nat} {cs : List Nat}
    (h : Valid r i a cs) (k : Nat)
    (same : ∀ j, i ≤ j → j < i+min k cs.length → q j = r j) :
    Valid q i a (cs.take k) := by
  induction cs generalizing i a k with
  | nil => simp [Valid]
  | cons b bs ih =>
    cases k with
    | zero => trivial
    | succ k =>
      simp only [List.length_cons] at same
      refine ⟨h.1.trans (by rw [same i le_rfl (by omega)]),ih h.2 k ?_⟩
      intro j lo hi
      exact same j (by omega) (by omega)

structure Session (n : Nat) where
  input : Input n
  result : Result
  width : Nat

structure Good (i a : Nat) (x : Input n) (s : Session n) : Prop where
  data : s.input = x
  sums : Valid (read x.rows) i a s.result.cache
  extent : s.width = s.result.cache.length
  bound : i+s.width ≤ n
  ran : Steps (done n) (step (read x.rows)) s.result.steps (i,(a,x.threshold))
    (s.result.out.1,(s.result.out.2,x.threshold))

def resume (i a : Nat) (x : Input n) (cs : List Nat) (k : Nat) :=
  let r := repair (read x.rows) (n-i) i a x.threshold cs
  (⟨x,r,k+r.reads⟩ : Session n)

theorem resume_good {i a : Nat} {x : Input n} {cs : List Nat} {k : Nat}
    (h : Valid (read x.rows) i a cs) (len : k = cs.length) (le : i+k ≤ n) :
    Good i a x (resume i a x cs k) := by
  have eq : i+(n-i) = n := by omega
  have cert := repair_steps (read x.rows) (n-i) i a x.threshold cs h
  rw [eq] at cert
  have acc := repair_accounting (read x.rows) (n-i) i a x.threshold cs
  dsimp only at acc
  exact ⟨rfl,repair_valid _ _ _ _ _ _ h,by simp only [resume,len,acc.1],
    by simp only [resume];omega,cert⟩

def limit (i k : Nat) : Edit n → Nat
  | .threshold _ => k
  | .set j _ => if j.val < i then k else min k (j.val-i)

def trim (cs : List Nat) (k l : Nat) := if l < k then cs.take l else cs

theorem impact (x : Input n) (d : Edit n) (i k : Nat) :
    limit i k d ≤ k ∧
    ∀ j, i ≤ j → j < i+limit i k d → read (applyEdit x d).rows j = read x.rows j := by
  cases d with
  | threshold => exact ⟨le_rfl,fun _ _ _ => rfl⟩
  | set j v =>
    simp only [limit,applyEdit]
    refine ⟨by split <;> omega,?_⟩
    intro p lo hi
    apply away
    split at hi <;> omega

def bypass (i k : Nat) : Edit n → Bool
  | .threshold _ => false
  | .set j _ => decide (j.val < i ∨ i+k ≤ j.val)

theorem off_path (x : Input n) (d : Edit n) (i k : Nat) (b : bypass i k d) :
    (applyEdit x d).threshold = x.threshold ∧
    ∀ j, i ≤ j → j < i+k → read (applyEdit x d).rows j = read x.rows j := by
  cases d with
  | threshold => contradiction
  | set j v =>
    simp only [bypass,decide_eq_true_eq] at b
    exact ⟨rfl,fun p lo hi => away _ _ _ (by omega)⟩

def process (i a : Nat) (s : Session n) (d : Edit n) : Session n :=
  let x := applyEdit s.input d
  let l := limit i s.width d
  let cs := trim s.result.cache s.width l
  if bypass i s.result.steps d then
    ⟨x,{s.result with cache := cs,reads := 0,cost := 0},l⟩
  else resume i a x cs l

theorem process_good {i a : Nat} {x : Input n} {s : Session n}
    (h : Good i a x s) (d : Edit n) :
    Good i a (applyEdit x d) (process i a s d) := by
  obtain ⟨rfl,hv,len,bound,run⟩ := h
  let l := limit i s.width d
  obtain ⟨le,eq⟩ := impact s.input d i s.width
  have ht := retain hv l (q := read (applyEdit s.input d).rows)
    (fun j lo hi => eq j lo (by unfold l at hi;omega))
  have e : trim s.result.cache s.width l = s.result.cache.take l := by
    unfold trim; split
    · rfl
    · exact (List.take_of_length_le (by omega)).symm
  have nlen : l = (s.result.cache.take l).length := by
    rw [List.length_take];unfold l;omega
  change l ≤ s.width at le
  unfold process
  dsimp only
  rw [e]
  split
  · rename_i b
    obtain ⟨t,reads⟩ := off_path s.input d i _ b
    refine ⟨rfl,ht,nlen,by change i+l ≤ n;omega,?_⟩
    simp only [t]
    exact transport run reads
  · exact resume_good ht nlen (by omega)

def start (i a : Nat) (x : Input n) := resume i a x [] 0

theorem start_good {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) :
    Good i a x (start i a x) :=
  resume_good (cs := []) (by trivial) rfl (by omega)

def meaning (i a : Nat) (x : Input n) :=
  (native n (read x.rows) (i,(a,x.threshold))).1

abbrev changes (n : Nat) : Incremental.ChangeObj := ⟨Input n,Edit n,applyEdit⟩

def ops (n i a : Nat) : Incremental.Stateful.Ops (changes n)
    (Incremental.replacement (Nat × Nat)) where
  State := Session n
  init := start i a
  observe s := s.result.out
  repair s d := let u := process i a s d; (u,u.result.out)

theorem laws {i : Nat} (hi : i ≤ n) (a : Nat) :
    Incremental.Stateful.Laws (meaning i a) (ops n i a) (Good i a) where
  init x := start_good hi a x
  repair x s d h := process_good h d
  observe x s h := by
    change s.result.out = _
    rw [meaning,native_of_steps h.ran]
  boundary _ _ _ _ := rfl

def play (i a : Nat) (x : Input n) (ds : List (Edit n)) :=
  ds.foldl (process i a) (start i a x)

theorem play_good {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) (ds : List (Edit n)) :
    Good i a (ds.foldl applyEdit x) (play i a x ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact start_good hi a x
  | append_singleton ds d ih =>
    simp only [play,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact process_good ih d

theorem play_correct {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) (ds : List (Edit n))
    (q : Nat → Nat) (reads : ∀ j < n, q j = read (ds.foldl applyEdit x).rows j) :
    let y := ds.foldl applyEdit x
    let z := (play i a x ds).result
    FirstHit (read y.rows) n (i,(a,y.threshold)) z.steps z.out ∧
    (compiled n q (i,(a,y.threshold))).1 = z.out := by
  have h := play_good hi a x ds
  refine ⟨(source_correct h.ran hi).1,?_⟩
  rw [representation_reuse _ _ _ reads,compiled_of_steps h.ran]

def discarded (i : Nat) (s : Session n) (d : Edit n) := s.width - limit i s.width d

theorem balance (s : Session n) (d : Edit n) (i a : Nat) :
    let z := process i a s d
    z.width + discarded i s d = s.width + z.result.reads := by
  have h := (impact s.input d i s.width).1
  simp only [discarded,process]
  split <;> simp only [resume] <;> omega

def readsLost (i a : Nat) : Session n → List (Edit n) → Nat × Nat
  | _, [] => (0,0)
  | s,d::ds =>
    let z := process i a s d
    let t := readsLost i a z ds
    (z.result.reads+t.1,discarded i s d+t.2)

theorem total_balance (i a : Nat) (s : Session n) (ds : List (Edit n)) :
    let r := readsLost i a s ds
    (ds.foldl (process i a) s).width + r.2 = s.width + r.1 := by
  induction ds generalizing s with
  | nil => simp [readsLost]
  | cons d ds ih =>
    have b := balance s d i a
    have e := ih (process i a s d)
    simp only [List.foldl_cons,readsLost] at *
    omega

theorem total_reads {i : Nat} (hi : i ≤ n) (a : Nat) (x : Input n) (ds : List (Edit n)) :
    let s := start i a x
    let t := readsLost i a s ds
    let r := s.result.reads + t.1
    r = (play i a x ds).width + t.2 ∧ r ≤ (n-i) + t.2 := by
  have e := (total_balance i a (start i a x) ds).symm
  have w : (start i a x).width = (start i a x).result.reads := by simp [start,resume]
  rw [w] at e
  have b := (play_good hi a x ds).bound
  refine ⟨e,?_⟩
  unfold play at b
  omega

theorem charge {i a : Nat} (s : Session n)
    (d : Edit n) :
    let z := process i a s d
    z.result.cost = if bypass i s.result.steps d then 0
      else 11*z.result.steps + 2*z.result.reads + 7 := by
  simp only [process]
  split
  · rfl
  · exact (repair_accounting _ _ _ _ _ _).2.2.2

theorem off_path_eq (i a : Nat) (s : Session n) (d : Edit n) (h : bypass i s.result.steps d) :
    let z := process i a s d
    z.result.out = s.result.out ∧ z.result.reads = 0 ∧ z.result.cost = 0 := by
  simp [process,h]

theorem trim_length (i : Nat) (s : Session n) (h : s.width = s.result.cache.length)
    (d : Edit n) : (trim s.result.cache s.width (limit i s.width d)).length =
      limit i s.width d := by
  have le := (impact s.input d i s.width).1
  unfold trim
  split
  · rw [List.length_take]
    omega
  · omega

theorem read_count {i a : Nat} {x : Input n} {s : Session n} (h : Good i a x s)
    (d : Edit n) :
    let z := process i a s d
    z.result.reads = if bypass i s.result.steps d then 0
      else z.result.steps - limit i s.width d := by
  simp only [process]
  split
  · rfl
  · simp only [resume,(repair_accounting _ _ _ _ _ _).2.1,trim_length i s h.extent]

end Resources.FirstHitScan.Edited

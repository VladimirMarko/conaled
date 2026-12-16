import Applications.Resources.Ternary
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Sharp examples with initially distinct or identical requests. -/
set_option autoImplicit false
set_option warningAsError true

namespace Resources.SignedHit.Ternary
open Sequences.OrderedSummary
variable {n i : Nat} {x y : Input n}

def credit (xs : List ℤ) := (xs.map (max 0)).sum

theorem credit_nonneg (xs : List ℤ) : 0 ≤ credit xs := by
  apply List.sum_nonneg
  simp

theorem credit_mono (xs ys : List ℤ) : credit xs ≤ credit (xs++ys) := by
  unfold credit
  rw [List.map_append,List.sum_append]
  have h := credit_nonneg ys
  unfold credit at h
  omega

theorem peak_le_credit (xs : List ℤ) : (summary weight xs).high ≤ credit xs := by
  induction xs with
  | nil => simp [credit]
  | cons a xs ih =>
    change (summary weight ([a]++xs)).high ≤ _
    rw [summary_append,summary_singleton,high_mul]
    have lo := (summary weight xs).start
    have hi : credit (a::xs) = max 0 a + credit xs := by simp [credit]
    rw [hi]
    change max (max 0 a) (a + _) ≤ _
    omega

private theorem write_bound (xs : List ℤ) (j : Nat) (v : ℤ) (k : Nat)
    (h : ∀ a ∈ xs, v ≤ a + (k : ℤ)) : (xs.set j v).sum ≤ xs.sum + k := by
  by_cases e : j < xs.length
  · have eq := List.sum_set xs j xs[j]
    rw [List.set_getElem_self e,ite_eq_left e] at eq
    have bound := h _ (List.getElem_mem e)
    rw [List.sum_set,ite_eq_left e,eq]
    omega
  · rw [List.set_eq_of_length_le (by omega)]
    omega

theorem credit_set (xs : List ℤ) (j : Nat) (v : ℤ) (h : Small v) :
    credit (xs.set j v) ≤ credit xs + 1 := by
  unfold credit
  rw [List.map_set]
  apply write_bound _ _ _ 1
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  have := h.2
  omega

theorem expensive (hi : i ≤ n) (x : Input n) (a : ℤ)
    (h : credit x.rows.toList < x.threshold-a) : stopAt i a x = n := by
  have limit : (fresh i a x).steps ≤ n-i := by simpa [tail] using (fresh_spec hi a x).1
  by_cases e : (fresh i a x).steps < n-i
  · have p := (within (fresh_spec hi a x) (j:=(fresh i a x).steps)
        (by simp [tail];omega)).mp le_rfl
    have c := peak_le_credit ((tail i x).take (fresh i a x).steps)
    have d := credit_mono ((tail i x).take (fresh i a x).steps)
      ((tail i x).drop (fresh i a x).steps)
    rw [List.take_append_drop] at d
    have t : credit (tail i x) ≤ credit x.rows.toList := by
      have g := credit_nonneg (x.rows.toList.take i)
      have f := congrArg credit (List.take_append_drop i x.rows.toList)
      unfold tail credit at *
      rw [List.map_append,List.sum_append] at f
      omega
    omega
  unfold stopAt
  omega

theorem indistinguishable (hi : i ≤ n) (eq : x.rows = y.rows)
    (a : ℤ) (k : Nat) (lx : credit x.rows.toList + k < x.threshold-a)
    (ly : credit y.rows.toList + k < y.threshold-a) : Window i a x y k := by
  intro es ok size
  induction es generalizing k x y with
  | nil =>
    simp only [List.foldl_nil]
    rw [expensive hi _ _ (by omega),expensive hi _ _ (by omega)]
  | cons e es ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.length_cons] at size
    cases e with
    | threshold t =>
      have same : change x (.threshold t) = change y (.threshold t) := by simp [change,eq]
      simp only [List.foldl_cons,same]
    | set j v =>
      have p (z : Input n) (h : credit z.rows.toList + k < z.threshold-a) :
          credit (change z (.set j v)).rows.toList + (↑es.length : ℤ) <
            (change z (.set j v)).threshold-a := by
        simp only [change,Vector.toList_set]
        have := credit_set z.rows.toList j v ok.1
        omega
      exact ih (by simp [change,eq])
        es.length (p x lx) (p y ly) ok.2 le_rfl

def zero (n : Nat) (t : ℤ) : Input n := ⟨Vector.replicate n 0,t⟩

theorem zero_legal (n : Nat) (t : ℤ) : Legal (zero n t) := by
  intro u h
  simp [zero] at h
  simp [Small,h.2]

theorem sharp (i n : Nat) (b : i+2 ≤ n) (a : ℤ) :
    let x := zero n (a + (n-i : ℕ) - 1)
    let y := zero n (a + (n-i : ℕ))
    Window i a x y (n-i-2) ∧ ¬ Window i a x y (n-i-1) := by
  intro x y
  constructor
  · apply indistinguishable (x:=x) (y:=y) (by omega) rfl
    all_goals simp [x,y,credit,zero];omega
  · rw [window_iff (by omega) (zero_legal _ _) (zero_legal _ _)]
    intro e
    have := congrArg Prod.snd e
    simp [key,level,zero] at this
    omega

theorem no_lift {xs ys : List ℤ} (j : Nat)
    (lx : xs.length = j+3) (ly : ys.length = j+3)
    (pre : xs.take j = ys.take j) (vx : xs[j]'(by omega) = 0) (vy : ys[j]'(by omega) = -1)
    (nx : (xs.take (j+2)).sum ≤ 0) (ny : (ys.take (j+2)).sum ≤ 0) (k : Nat) (hk : k < j+3) :
    peak xs k = peak ys k := by
  have b : peak xs j = peak ys j := by simp [peak,pre]
  have sx : (xs.take j).sum ≤ peak xs j := by rw [←total_eq];exact Peak.finish _
  have sy : (ys.take j).sum ≤ peak ys j := by rw [←total_eq];exact Peak.finish _
  have ax : peak xs (j+1) = peak xs j := by rw [high_step _ _ (by omega),vx];omega
  have ay : peak ys (j+1) = peak ys j := by rw [high_step _ _ (by omega),vy];omega
  by_cases a : k ≤ j
  · have e := congrArg (List.take k) pre
    simp only [List.take_take,Nat.min_eq_left a] at e
    simp [peak,e]
  by_cases eq : k = j+1
  · rw [eq,ax,ay,b]
  have f (t : List ℤ) (h : t.length = j+3) (neg : (t.take (j+2)).sum ≤ 0) :
      peak t (j+2) = peak t (j+1) := by
    have lower : 0 ≤ peak t (j+1) := Peak.start _
    have last : (t.take (j+1)).sum ≤ peak t (j+1) := by rw [←total_eq];exact Peak.finish _
    rw [List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton] at neg
    rw [high_step t (j+1) (by omega)]
    omega
  rw [show k = j+2 by omega,f _ lx nx,f _ ly ny,ax,ay,b]

theorem set_sum (xs : List ℤ) (h : ∀ a ∈ xs, Small a) (v : ℤ) (u : Small v)
    (p : Nat) : (xs.set p v).sum ≤ xs.sum+2 := by
  apply write_bound _ _ _ 2
  intro a ha
  have lo := (h a ha).1
  have hi := u.2
  omega

/-- Sum allowed after remaining writes. A request that stops immediately
must be changed before the hidden pair can be distinguished. -/
def Gap (j : Nat) (a : ℤ) (x : Input (j+3)) (k : Nat) :=
  (x.rows.toList.take (j+2)).sum + 2*(k:ℤ) ≤ if x.threshold ≤ a then 2 else 0

theorem hidden (j : Nat) (a : ℤ) {x y : Input (j+3)}
    (hx : Legal x) (hy : Legal y) (eq : x.threshold = y.threshold)
    (pre : x.rows.toList.take j = y.rows.toList.take j)
    (vx : x.rows.toList[j]'(by simp) = 0) (vy : y.rows.toList[j]'(by simp) = -1)
    (post : x.rows.toList.drop (j+1) = y.rows.toList.drop (j+1))
    (k : Nat) (gx : Gap j a x k) (gy : Gap j a y k) : Window 0 a x y k := by
  intro es ok size
  induction es generalizing x y k with
  | nil =>
    by_cases u : x.threshold ≤ a
    · have p := (at_zero (i:=0) (by omega) a x (by omega)).mpr (by omega)
      have q := (at_zero (i:=0) (by omega) a y (by omega)).mpr (by omega)
      simp only [List.foldl_nil,stopAt]
      omega
    unfold Gap at gx gy
    have b : proper 0 x = proper 0 y := by
      funext i
      simp only [proper,profile,ite_eq_left i.isLt,tail,List.drop_zero]
      exact no_lift j (by simp) (by simp) pre vx vy (by omega) (by omega) i (by omega)
    simp only [List.foldl_nil,stopAt]
    exact congrArg (0+·) (steps_eq_of_mode (by omega) b (by rw [eq]))
  | cons d ds ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.length_cons] at size
    have ge (z : Input (j+3)) (hz : Legal z) (g : Gap j a z k) :
        Gap j a (change z d) ds.length := by
      unfold Gap at g ⊢
      cases d with
      | threshold t => simp only [change];omega
      | set f v =>
        have le := set_sum (z.rows.toList.take (j+2))
          (fun _ h => hz _ (List.mem_of_mem_take h)) v ok.1 f
        simp only [change,Vector.toList_set,List.take_set]
        omega
    have ax := ge x hx gx
    have ay := ge y hy gy
    cases d with
    | threshold t => exact ih hx hy rfl pre vx vy post _ ax ay ok.2 le_rfl
    | set f v =>
      by_cases h : f.val = j
      · have same : change x (.set f v) = change y (.set f v) := by
          simp only [change,eq,Input.mk.injEq,and_true]
          apply Vector.toList_inj.mp
          simp only [Vector.toList_set,h]
          simp [List.set_eq_take_append_cons_drop,pre,post]
        simp only [List.foldl_cons,same]
      apply ih (legal x hx _ ok.1) (legal y hy _ ok.1) eq _ _ _ _ _ ax ay ok.2 le_rfl
      · simp only [change,Vector.toList_set,List.take_set,pre]
      · simp only [change,Vector.toList_set,List.getElem_set_ne (by omega),vx]
      · simp only [change,Vector.toList_set,List.getElem_set_ne (by omega),vy]
      · simp only [change,Vector.toList_set,List.drop_set,post]

def pit (j : Nat) (a v : ℤ) : Input (j+3) :=
  ⟨⟨(List.replicate j (-1) ++ [v,-1,-1]).toArray, by simp⟩,a⟩

theorem pit_small (j : Nat) (a v : ℤ) (h : Small v) : Legal (pit j a v) := by
  intro z hz
  simp [pit] at hz
  unfold Small at *
  omega

theorem pit_gap (j : Nat) (a v : ℤ) (h : v ≤ 0) :
    Gap j a (pit j a v) (budget (j+3)-1) := by
  have t : ((pit j a v).rows.toList.take (j+2)).sum = -(j:ℤ)+v-1 := by
    simp [pit,List.take_append,sub_eq_add_neg,add_assoc]
  unfold Gap
  rw [t,ite_eq_left (show (pit j a v).threshold ≤ a from le_rfl)]
  unfold budget
  split <;> omega

theorem exact_dip (j : Nat) (a : ℤ) :
    let x := pit j a 0
    let y := pit j a (-1)
    Window 0 a x y (budget (j+3)-1) ∧ ¬ Window 0 a x y (budget (j+3)) := by
  intro x y
  have hx : Legal x := pit_small _ _ _ (by simp [Small])
  have hy : Legal y := pit_small _ _ _ (by simp [Small])
  constructor
  · apply hidden j a hx hy rfl _ _ _ _ _ (pit_gap _ _ _ le_rfl) (pit_gap _ _ _ (by decide))
    all_goals simp [x,y,pit,List.drop_append]
  · intro w
    have h := view_iff.mp (recover (by omega) hx hy w (by simp))
    have eq := prefix_eq (by simp [tail]) h (j+1) (by simp [tail])
    have e := congrArg (fun l => l[j]?) eq
    simp [x,y,tail,pit] at e

private theorem two (a : ℤ) :
    let x := zero 2 a
    let y := touch x ⟨0,by decide⟩ 1
    Window 0 a x y 0 ∧ ¬ Window 0 a x y 1 := by
  intro x y
  constructor
  · intro es _ h
    have p := (at_zero (i:=0) (by decide) a x (by decide)).mpr (by simp [x,zero])
    have q := (at_zero (i:=0) (by decide) a y (by decide)).mpr (by simp [x,y,touch,zero,change])
    rw [List.eq_nil_of_length_eq_zero (by omega : es.length = 0)]
    simp only [stopAt,List.foldl_nil]
    omega
  · intro w
    have ex : Legal x := zero_legal _ _
    have ey : Legal y := legal x ex _ (by change Small 1;simp [Small])
    have v := recover (i:=0) (by decide) ex ey w (by decide)
    have p := view_iff.mp v 0 (by simp [tail])
    simp [probe,x,y,zero,touch,tail,change] at p

private theorem all_lengths (i n : Nat) (h : i+2 ≤ n) :
    ∃ x y : Input n, Legal x ∧ Legal y ∧ Window i 0 x y (n-i-2) ∧ key i 0 x ≠ key i 0 y := by
  obtain ⟨p,d⟩ := sharp i n h 0
  exact ⟨_,_,zero_legal _ _,zero_legal _ _,p,fun e =>
    d ((window_iff (by omega) (zero_legal _ _) (zero_legal _ _) _).mpr e)⟩

private theorem same (j : Nat) :
    ∃ x y : Input (j+3), x.threshold = y.threshold ∧ Legal x ∧ Legal y ∧
      Window 0 0 x y (budget (j+3)-1) ∧ key 0 0 x ≠ key 0 0 y := by
  obtain ⟨p,d⟩ := exact_dip j 0
  refine ⟨pit j 0 0,pit j 0 (-1),rfl,?_,?_,p,?_⟩
  · exact pit_small _ _ _ (by simp [Small])
  · exact pit_small _ _ _ (by simp [Small])
  intro e
  apply d
  have eq := (same_request (i:=0) (n:=j+3) (a:=0) (x:=pit j 0 0) (y:=pit j 0 (-1))
    (by omega) (pit_small _ _ _ (by simp [Small])) (pit_small _ _ _ (by simp [Small])) rfl).mpr e
  simpa using eq

/-- A high request is indistinguishable from any still higher one, even
through common assignments. For suffixes of length at least two,
this fails with arbitrary integer writes. -/
private theorem clipped (hi : i ≤ n) (hx : Legal x) (a : ℤ) (k : Nat) :
    let y := change x (.threshold (a+(n-i : ℕ)))
    let z := change x (.threshold (a+(n-i : ℕ)+1))
    Window i a y z k := by
  intro y z
  apply sufficient hi (x := y) (y := z) hx hx
  refine Prod.ext ?_ ?_
  · rfl
  change level (n-i) (a+(n-i : ℕ)-a) = level (n-i) (a+(n-i : ℕ)+1-a)
  unfold level
  omega

def display : IO Unit := do
  for j in [0,1,2,3,4,5,60,61,62,508] do
    let m := j+3
    let x := pit j 0 0
    let y := pit j 0 (-1)
    let u := j/2
    let ds : List (Edit (j+3)) :=
      raiseTo u (j-u) ++ [.set ⟨j+1,by omega⟩ 1,.threshold (↑(j-u) - (u:ℤ) + 1)]
    let large : List (Edit (j+3)) := [.set ⟨j+1,by omega⟩ (j+1 : ℕ), .threshold 1]
    unless stopAt 0 0 (large.foldl change x) == m-1 &&
        stopAt 0 0 (large.foldl change y) == m do throw (IO.userError "unbounded")
    let ramped := raiseTo (n:=j+3) 0 (m-1)
    let l := stopAt 0 0 (ds.foldl change x)
    let r := stopAt 0 0 (ds.foldl change y)
    let s := stopAt 0 0 (ramped.foldl change (zero m (m-1:ℕ)))
    let t := stopAt 0 0 (ramped.foldl change (zero m m))
    unless l == m-1 && r == m && s == m-1 && t == m && ds.length == budget m do
      throw (IO.userError "separation")
    IO.println s!"{[m,ramped.length,s,t,ds.length,l,r]}"

end Resources.SignedHit.Ternary

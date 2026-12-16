import Applications.Resources.IndexView

/-! Short distinguishing histories for the absolute stopping index under ternary assignments. -/
set_option autoImplicit false
set_option warningAsError true

namespace Resources.SignedHit.Ternary
open Incremental.Future Sequences.OrderedSummary
variable {n i : Nat} {x y : Input n} {a : ℤ}

def Small (v : ℤ) := -1 ≤ v ∧ v ≤ 1
def Legal (x : Input n) := ∀ u ∈ x.rows.toList, Small u

def Allowed : Edit n → Prop
  | .set _ v => Small v
  | .threshold _ => True

/-- Equal observations after every legal history through the given length. -/
def Window (i : Nat) (a : ℤ) (x y : Input n) (k : Nat) :=
  ∀ es : List (Edit n), (∀ e ∈ es, Allowed e) → es.length ≤ k →
    stopAt i a (es.foldl change x) = stopAt i a (es.foldl change y)

/-- Distinct positive residuals at or above the suffix length are unobservable. -/
def level (m : Nat) (z : ℤ) := min (m : ℤ) (max 0 z)
def key (i : Nat) (a : ℤ) (x : Input n) := (view i x,level (n-i) (x.threshold-a))

theorem upper {xs : List ℤ} (h : ∀ u ∈ xs, Small u) (j : Nat) (b : j ≤ xs.length) :
    peak xs j ≤ j := by
  induction j with
  | zero => simp [peak]
  | succ j ih =>
    have le : (xs.take j).sum ≤ peak xs j := by rw [← total_eq];exact Peak.finish _
    have hx := (h xs[j] (List.getElem_mem (by omega))).2
    have p := ih (by omega)
    rw [high_step xs j (by omega)]
    omega

theorem cut_level (hi : i ≤ n) (hx : Legal x) (a : ℤ) {j : Nat} (lt : j < n-i) :
    (fresh i a x).steps ≤ j ↔ level (n-i) (x.threshold-a) ≤ peak (tail i x) j := by
  have h := upper (xs := tail i x) (fun u h => hx _ (List.mem_of_mem_drop h)) j (by simp [tail];omega)
  have lo : 0 ≤ peak (tail i x) j := (summary weight ((tail i x).take j)).start
  have eq := cut hi a x x.threshold lt
  rw [profile,ite_eq_left lt] at eq
  change (fresh i a x).steps ≤ j ↔ _ ≤ peak (tail i x) j at eq
  rw [eq]
  unfold level
  omega

theorem read (hi : i ≤ n) (hx : Legal x) (hy : Legal y) (e : key i a x = key i a y) :
    stopAt i a x = stopAt i a y := by
  obtain ⟨s,h⟩ := Prod.mk.injEq .. |>.mp e
  have bx : (fresh i a x).steps ≤ n-i := by simpa [tail] using (fresh_spec hi a x).1
  have byy : (fresh i a y).steps ≤ n-i := by simpa [tail] using (fresh_spec hi a y).1
  have p (j) (b : j < n-i) : (fresh i a x).steps ≤ j ↔ (fresh i a y).steps ≤ j := by
    rw [cut_level hi hx a b,cut_level hi hy a b,h,
      seen_high (by simp [tail]) (view_iff.mp s) j (by simp [tail];omega)]
  unfold stopAt
  rcases lt_trichotomy (fresh i a x).steps (fresh i a y).steps with u|u|u
  · have := p _ (lt_of_lt_of_le u byy)
    omega
  · omega
  · have := p _ (lt_of_lt_of_le u bx)
    omega

theorem legal (x : Input n) (h : Legal x) (e : Edit n) (ok : Allowed e) :
    Legal (change x e) := by
  cases e with
  | threshold => exact h
  | set j v =>
    intro u hu
    simp only [change,Vector.toList_set] at hu
    obtain ⟨k,b,rfl⟩ := List.mem_iff_getElem.mp hu
    rw [List.getElem_set]
    split
    · exact ok
    · exact h _ (List.getElem_mem _)

theorem keep (e : Edit n) (h : key i a x = key i a y) :
    key i a (change x e) = key i a (change y e) := by
  obtain ⟨s,m⟩ := Prod.mk.injEq .. |>.mp h
  cases e with
  | threshold => exact Prod.ext s rfl
  | set j v =>
    apply Prod.ext _ m
    change view i _ = view i _
    rw [view_iff]
    have seen := view_iff.mp s
    simp only [change,tail,Vector.toList_set,List.drop_set]
    split
    · exact seen
    · exact seen_set (by simp [tail]) seen _ _

theorem sufficient (hi : i ≤ n) (hx : Legal x) (hy : Legal y) (e : key i a x = key i a y)
    (k : Nat) : Window i a x y k := by
  intro es ok size
  induction es generalizing x y with
  | nil => exact read hi hx hy e
  | cons d ds ih =>
    rw [List.forall_mem_cons] at ok
    exact ih (legal _ hx _ ok.1) (legal _ hy _ ok.1) (keep _ e) ok.2 (by simp at size; omega)

def raiseTo (i : Nat) : Nat → List (Edit n)
  | 0 => []
  | j+1 => raiseTo i j ++ if h : i+j < n then [.set ⟨i+j,h⟩ 1] else []

theorem ramp (x : Input n) (i j : Nat) (b : i+j ≤ n) :
    let ds := raiseTo (n := n) i j
    let y := ds.foldl change x
    ds.length = j ∧ (∀ e ∈ ds, Allowed e) ∧ y.threshold = x.threshold ∧
    (tail i y).take j = List.replicate j 1 ∧
    (tail i y).drop j = (tail i x).drop j := by
  induction j with
  | zero => simp [raiseTo]
  | succ j ih =>
    obtain ⟨l,ok,z,t,d⟩ := ih (by omega)
    simp only [raiseTo,dite_eq_left (show i+j < n by omega),List.length_append,l,List.length_singleton,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨trivial,?_,z,?_⟩
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact ok _ h
      · obtain rfl := List.mem_singleton.mp h; simp [Allowed,Small]
    let y := (raiseTo i j).foldl change x
    have e : tail i (change y (.set ⟨i+j,by omega⟩ 1)) = (tail i y).set j 1 := by
      simp only [tail,change,Vector.toList_set,←List.set_drop]
    rw [e,List.take_succ_eq_append_getElem (by simp [tail];omega),List.take_set_of_le le_rfl]
    constructor
    · simp [y,t,List.replicate_succ']
    · rw [List.drop_set,ite_eq_left (by omega)]
      simpa only [List.drop_drop] using congrArg (List.drop 1) d

theorem dip {xs : List ℤ} (h : ∀ u ∈ xs, Small u) (j : Nat) (b : j ≤ xs.length) :
    peak xs j ≤ (xs.take j).sum + j := by
  induction j with
  | zero => simp [peak]
  | succ j ih =>
    have hx := (h xs[j] (List.getElem_mem (by omega))).1
    have p := ih (by omega)
    rw [high_step xs j (by omega),List.take_succ_eq_append_getElem (by omega),
      List.sum_append,List.sum_singleton]
    omega

theorem slope (xs : List ℤ) (j k : Nat) (b : j+k ≤ xs.length)
    (h : (xs.drop j).take k = List.replicate k 1) :
    peak xs (j+k) = max (peak xs j) ((xs.take j).sum + k) ∧
    (xs.take (j+k)).sum = (xs.take j).sum + k := by
  induction k with
  | zero =>
    have le : (xs.take j).sum ≤ peak xs j := by rw [←total_eq]; exact Peak.finish _
    simp [le]
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by simp;omega), List.replicate_succ'] at h
    obtain ⟨t,e⟩ := List.append_inj h (by simp;omega)
    rw [List.getElem_drop] at e
    have a := List.singleton_inj.mp e
    obtain ⟨p,s⟩ := ih (by omega) t
    rw [←Nat.add_assoc,high_step xs (j+k) (by omega),List.take_succ_eq_append_getElem (by omega),
      List.sum_append,List.sum_singleton,a,p,s]
    omega

theorem before (x : Input n) (i j : Nat) :
    (((raiseTo i j).foldl change x).rows.toList.take i) = x.rows.toList.take i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [raiseTo,List.foldl_append]
    split
    · simp only [List.foldl_cons,List.foldl_nil,change, Vector.toList_set,
        List.take_set_of_le (Nat.le_add_right _ _),ih]
    · exact ih

/-- Fill the last k entries of the prefix with ones. If at most k earlier
entries remain, the new endpoint attains the prefix high. -/
theorem lift_dip (hx : Legal x) {k j : Nat} (small : j ≤ k) (b : i+j+k ≤ n) :
    let ds := raiseTo (n := n) (i+j) k
    let z := tail i (ds.foldl change x)
    peak z (j+k) = (tail i x |>.take j).sum + k ∧
    (z.take (j+k)).sum = (tail i x |>.take j).sum + k ∧
    z[j+k]? = (tail i x)[j+k]? := by
  intro ds z
  have pre : z.take j = (tail i x).take j := by
    simpa only [z,tail,ds,List.drop_take,Nat.add_sub_cancel_left] using
      congrArg (List.drop i) (before x (i+j) k)
  obtain ⟨_,_,_,t,d⟩ := ramp x (i+j) k b
  have eq : z.drop j = tail (i+j) (ds.foldl change x) := by simp [z,tail]
  have a := slope z j k (by simp [z,tail];omega) (by rw [eq];exact t)
  rw [pre,show peak z j = peak (tail i x) j from by unfold peak;rw [pre]] at a
  have lim := dip (xs:=tail i x) (fun _ h => hx _ (List.mem_of_mem_drop h))
    j (by simp [tail];omega)
  refine ⟨by omega,a.2,?_⟩
  have post : (z.drop j).drop k = ((tail i x).drop j).drop k := by
    rw [eq,d];simp [tail]
  have head := congrArg (fun l => l[0]?) post
  simp only [List.drop_drop,List.getElem?_drop,Nat.add_zero] at head
  exact head

theorem ramp_test (hi : i ≤ n) (x : Input n) (hx : Legal x) (a : ℤ) (j : Nat) (b : j < n-i) :
    stopAt i a ((raiseTo i j).foldl change x) ≤ i+j ↔ x.threshold-a ≤ j := by
  let z := (raiseTo i j).foldl change x
  obtain ⟨_,_,t,_⟩ := ramp x i j (by omega)
  have p : peak (tail i z) j = j := by
    have h := (lift_dip (i:=i) (j:=0) (k:=j) hx (by omega) (by omega)).1
    simpa [z] using h
  have u := cut hi a z z.threshold b
  rw [profile,ite_eq_left b] at u
  change (fresh i a z).steps ≤ j ↔ z.threshold-a ≤ peak (tail i z) j at u
  rw [p,t] at u
  simpa [stopAt,z] using u

theorem same_level (hi : i ≤ n) (hx : Legal x) (hy : Legal y) (w : Window i a x y (n-i-1)) :
    level (n-i) (x.threshold-a) = level (n-i) (y.threshold-a) := by
  have test (j) (b : j < n-i) : x.threshold-a ≤ j ↔ y.threshold-a ≤ (j : ℤ) := by
    obtain ⟨l,ok,_⟩ := ramp x i j (by omega)
    rw [←ramp_test hi x hx a j b,←ramp_test hi y hy a j b,w _ ok (by omega)]
  by_cases h : level (n-i) (x.threshold-a) < level (n-i) (y.threshold-a)
  · unfold level at h
    have := test (x.threshold-a).toNat (by omega)
    omega
  by_cases g : level (n-i) (y.threshold-a) < level (n-i) (x.threshold-a)
  · unfold level at g
    have := test (y.threshold-a).toNat (by omega)
    omega
  omega

theorem maxima (hi : i ≤ n) {k} (w : Window i a x y k)
    (es : List (Edit n)) (ok : ∀ e ∈ es, Allowed e) (size : es.length < k)
    (j : Nat) (lt : j < n-i) :
    peak (tail i (es.foldl change x)) j = peak (tail i (es.foldl change y)) j := by
  have eq (t) := w (es ++ [.threshold t]) (by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact ok _ h
    · obtain rfl := List.mem_singleton.mp h; trivial) (by simp;omega)
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,stopAt,Nat.add_right_inj] at eq
  have p := congrFun ((index_iff hi a _ _).mp (show ∀ t,
      (fresh i a (ask (es.foldl change x) t)).steps =
        (fresh i a (ask (es.foldl change y) t)).steps from eq)) ⟨j,lt⟩
  simpa [proper,profile,lt,peak] using p

theorem next_peak {xs : List ℤ} {j : Nat} {v : ℤ} (lt : j < xs.length)
    (p : peak xs j = v) (s : (xs.take j).sum = v) :
    peak xs (j+1) = v + max 0 (xs[j]?.getD 0) := by
  rw [high_step _ _ lt,p,s,getElem?_pos xs j lt,Option.getD_some]
  omega

theorem extra_peak {xs : List ℤ} {j : Nat} {v : ℤ} (lt : j+1 < xs.length)
    (p : peak xs j = v) (s : (xs.take j).sum = v) (lo : -1 ≤ xs[j]) :
    peak (xs.set (j+1) 1) (j+2) = v + xs[j] + 1 := by
  have a := high_step xs j (by omega)
  have b : (xs.take (j+1)).sum = v + xs[j] := by
    rw [List.take_succ_eq_append_getElem (by omega),List.sum_append,List.sum_singleton,s]
  have h := (pulse xs (j+1) lt 1 (by omega)).1
  exact h.trans (by rw [b])

def budget (m : Nat) := if m ≤ 2 then m-1 else (m-2)/2+2

/-- After lifting half the preceding prefix, one more write and a
threshold request suffice to see even a nonpositive interior contribution. -/
theorem recover (hi : i ≤ n) (hx : Legal x) (hy : Legal y)
    {h : Nat} (w : Window i a x y h) (enough : budget (n-i) ≤ h) : view i x = view i y := by
  have get (j) (b : j+1 < n-i) (earlier : (tail i x).take j = (tail i y).take j) :
      max 0 ((tail i x)[j]?.getD 0) = max 0 ((tail i y)[j]?.getD 0) ∧
      (j+2 < n-i → (tail i x)[j]? = (tail i y)[j]?) := by
    let u := j/2
    let v := j-u
    have uv : u+v = j := by unfold u v; omega
    have le : u ≤ v := by unfold u v; omega
    have fits : i+u+v ≤ n := by omega
    have first : v < h := by unfold budget at enough; split at enough <;> omega
    have second : j+2 < n-i → v+1 < h := by unfold budget at enough; split at enough <;> omega
    let es := raiseTo (n:=n) (i+u) v
    let X := tail i (es.foldl change x)
    let Y := tail i (es.foldl change y)
    have lx : j+1 < X.length := by simp [X,tail];omega
    have ly : j+1 < Y.length := by simp [Y,tail];omega
    obtain ⟨l,ok,_⟩ := ramp x (i+u) v fits
    obtain ⟨px,sx,ex⟩ := lift_dip hx le fits
    obtain ⟨py,sy,ey⟩ := lift_dip hy le fits
    have e := congrArg (List.take u) earlier
    simp only [List.take_take,Nat.min_eq_left (show u ≤ j by omega)] at e
    rw [uv,e] at px sx
    rw [uv] at ex py sy ey
    rw [← ex,← ey]
    constructor
    · have h := maxima hi w _ ok (by omega) _ b
      rw [next_peak (xs := X) (by omega) px sx,next_peak (xs := Y) (by omega) py sy] at h
      exact add_left_cancel h
    intro room
    let f : Fin n := ⟨i+(j+1),by omega⟩
    have h := maxima hi w (es ++ [.set f 1]) (by
      intro e he
      rcases List.mem_append.mp he with h|h
      · exact ok _ h
      · obtain rfl := List.mem_singleton.mp h; simp [Allowed,Small]) (by simp [es];omega) _ room
    have lb (z : Input n) (hz : Legal z) :
        -1 ≤ (tail i z)[j]'(by simp [tail];omega) :=
      (hz _ (List.mem_of_mem_drop (List.getElem_mem _))).1
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,tail,change,f,
      Vector.toList_set,←List.set_drop] at h
    have lox : -1 ≤ X[j] := by
      have e := ex
      rw [getElem?_pos X _ (by omega),getElem?_pos _ _ (by simp [tail];omega)] at e
      rw [Option.some.inj e];exact lb _ hx
    have loy : -1 ≤ Y[j] := by
      have e := ey
      rw [getElem?_pos Y _ (by omega),getElem?_pos _ _ (by simp [tail];omega)] at e
      rw [Option.some.inj e];exact lb _ hy
    change peak (X.set (j+1) 1) (j+2) = peak (Y.set (j+1) 1) (j+2) at h
    rw [extra_peak lx px sx lox,extra_peak ly py sy loy] at h
    rw [getElem?_pos X _ (by omega),getElem?_pos Y _ (by omega)]
    congr 1
    omega
  have initial (j) (b : j+1 < n-i) : (tail i x).take j = (tail i y).take j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have eq := ih (by omega)
      have k := (get j (by omega) eq).2 b
      have lx : j < (tail i x).length := by simp [tail];omega
      have ly : j < (tail i y).length := by simp [tail];omega
      rw [getElem?_pos (tail i x) j lx,getElem?_pos (tail i y) j ly] at k
      rw [List.take_succ_eq_append_getElem lx,List.take_succ_eq_append_getElem ly,eq,Option.some.inj k]
  rw [view_iff]
  intro j b
  simp [tail] at b
  have e := initial j b
  exact Prod.ext (congrArg List.sum e) (get j b e).1

theorem window_iff (hi : i ≤ n) (hx : Legal x) (hy : Legal y) (a : ℤ) :
    Window i a x y (n-i-1) ↔ key i a x = key i a y :=
  ⟨fun w => Prod.ext (recover hi hx hy w (by unfold budget; split <;> omega)) (same_level hi hx hy w),fun e => sufficient hi hx hy e _⟩

theorem same_request (hi : i ≤ n) (hx : Legal x) (hy : Legal y)
    (same : level (n-i) (x.threshold-a) = level (n-i) (y.threshold-a)) :
    Window i a x y (budget (n-i)) ↔ key i a x = key i a y :=
  ⟨fun w => Prod.ext (recover hi hx hy w le_rfl) same,fun e => sufficient hi hx hy e _⟩

end Resources.SignedHit.Ternary

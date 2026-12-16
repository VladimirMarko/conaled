import Applications.Resources.SignedProfile

/-! What point assignments can distinguish when only the absolute stopping
index is published. A proper prefix excludes the complete suffix. -/
namespace Resources.SignedHit
open Incremental.Future Sequences.OrderedSummary
variable {n i : Nat} {x y : Input n} {a : ℤ}

def peak (xs : List ℤ) (j : Nat) := (summary weight (xs.take j)).high

theorem high_step (xs : List ℤ) (j : Nat) (h : j < xs.length) :
    peak xs (j+1) = max (peak xs j) ((xs.take j).sum + max 0 xs[j]) := by
  unfold peak
  rw [List.take_succ_eq_append_getElem h,summary_append,summary_singleton,high_mul,total_eq]
  rfl

theorem pulse (xs : List ℤ) (j : Nat) (h : j < xs.length) (v : ℤ)
    (big : peak xs j ≤ (xs.take j).sum + v) :
    peak (xs.set j v) (j+1) = (xs.take j).sum + v ∧
    ((xs.set j v).take (j+1)).sum = (xs.take j).sum + v := by
  have le : (xs.take j).sum ≤ peak xs j := by rw [← total_eq];exact Peak.finish _
  have b : j < (xs.set j v).length := by simpa
  have e : (xs.set j v).take j = xs.take j := List.take_set_of_le le_rfl
  have f : (xs.set j v)[j] = v := by simp
  rw [high_step _ _ b,List.take_succ_eq_append_getElem b,e,f]
  simp [peak,e]
  unfold peak at *
  omega

def probe (xs : List ℤ) (j : Nat) := ((xs.take j).sum, max 0 (xs[j]?.getD 0))

def Tests (xs ys : List ℤ) :=
  (∀ j, j < xs.length → peak xs j = peak ys j) ∧
  ∀ p v j, p < xs.length → j < xs.length → peak (xs.set p v) j = peak (ys.set p v) j

theorem probe_eq {xs ys : List ℤ} (len : xs.length = ys.length) (h : Tests xs ys)
    (j : Nat) (b : j+1 < xs.length) : probe xs j = probe ys j := by
  have sum : (xs.take j).sum = (ys.take j).sum := by
    let v := max (peak xs j - (xs.take j).sum) (peak ys j - (ys.take j).sum)
    have x := pulse xs j (by omega) v (by unfold v;omega)
    have y := pulse ys j (by omega) v (by unfold v;omega)
    have := h.2 j v (j+1) (by omega) b
    omega
  apply Prod.ext sum
  simp only [probe,getElem?_pos xs j (by omega),getElem?_pos ys j (by omega),Option.getD_some]
  cases j with
  | zero =>
    have e := h.1 1 b
    rw [high_step xs 0 (by omega),high_step ys 0 (by omega)] at e
    simp [peak] at e
    omega
  | succ i =>
    let v := max (peak xs i - (xs.take i).sum) (peak ys i - (ys.take i).sum)
    have x := pulse xs i (by omega) v (by unfold v;omega)
    have y := pulse ys i (by omega) v (by unfold v;omega)
    have eq := h.2 i v (i+1) (by omega) (by omega)
    have e := h.2 i v (i+1+1) (by omega) b
    rw [high_step _ (i+1) (by simp;omega),high_step _ (i+1) (by simp;omega),
      List.getElem_set_ne (by omega),List.getElem_set_ne (by omega)] at e
    omega

def Seen (xs ys : List ℤ) := ∀ j, j+1 < xs.length → probe xs j = probe ys j

theorem prefix_eq {xs ys : List ℤ} (len : xs.length = ys.length) (s : Seen xs ys)
    (j : Nat) (b : j+1 < xs.length) : xs.take j = ys.take j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have h : (xs.take (j+1)).sum = (ys.take (j+1)).sum := congrArg Prod.fst (s (j+1) b)
    rw [List.take_succ_eq_append_getElem (l:=xs) (by omega),List.take_succ_eq_append_getElem (l:=ys) (by omega),e] at h ⊢
    simp only [List.sum_append,List.sum_singleton,add_right_inj] at h
    rw [h]

theorem seen_set {xs ys : List ℤ} (len : xs.length = ys.length) (s : Seen xs ys)
    (p : Nat) (v : ℤ) : Seen (xs.set p v) (ys.set p v) := by
  intro j b
  rw [List.length_set] at b
  have e := congrArg Prod.snd (s j b)
  simp only [probe,List.take_set,prefix_eq len s j b,List.getElem?_set] at e ⊢
  split <;> simp [len,e]

theorem seen_high {xs ys : List ℤ} (len : xs.length = ys.length) (s : Seen xs ys)
    (j : Nat) (b : j < xs.length) : peak xs j = peak ys j := by
  cases j with
  | zero => rfl
  | succ j =>
    have e := s j b
    simp only [probe,getElem?_pos xs j (by omega),getElem?_pos ys j (by omega),Option.getD_some,
      Prod.mk.injEq] at e
    rw [high_step _ j (by omega),high_step _ j (by omega),e.1,e.2]
    simp [peak,prefix_eq len s j b]

def trim (xs : List ℤ) :=
  (xs.take (xs.length-2),if xs.length < 2 then 0 else (probe xs (xs.length-2)).2)

theorem seen_iff_trim {xs ys : List ℤ} (len : xs.length = ys.length) :
    Seen xs ys ↔ trim xs = trim ys := by
  simp only [trim,← len,Prod.mk.injEq]
  constructor
  · intro s
    split
    · have e : xs.length - 2 = 0 := by omega
      simp [e]
    · exact ⟨prefix_eq len s _ (by omega),congrArg Prod.snd (s _ (by omega))⟩
  · rintro ⟨p,h⟩ j b
    have t := congrArg (List.take j) p
    simp only [List.take_take,Nat.min_eq_left (show j ≤ xs.length-2 by omega)] at t
    apply Prod.ext (show (xs.take j).sum = (ys.take j).sum from congrArg List.sum t)
    by_cases e : j = xs.length-2
    · subst j
      simpa only [ite_eq_right (by omega : ¬ xs.length < 2)] using h
    have k := congrArg (fun l => l[j]?) p
    simp only [List.getElem?_take,ite_eq_left (show j < xs.length-2 by omega)] at k
    simp only [probe,k]

def view (i : Nat) (x : Input n) (j : Fin (n-i-1)) := probe (tail i x) j

theorem view_iff : view i x = view i y ↔ Seen (tail i x) (tail i y) := by
  have l : (tail i x).length = n-i := by simp [tail]
  exact ⟨fun h j b => congrFun h ⟨j,by omega⟩,fun h => funext (fun j => h j (by omega))⟩

theorem recover_view (hi : i ≤ n) (h : ProbeTwo i a x y) : view i x = view i y := by
  have l : (tail i x).length = n-i := by simp [tail]
  have p (z w : Input n)
      (all : ∀ t, stopAt i a (ask z t) = stopAt i a (ask w t)) (j : Nat) (lt : j < n-i) :
      peak (tail i z) j = peak (tail i w) j := by
    have e := congrFun ((index_iff hi a z w).mp (fun t => Nat.add_left_cancel (all t))) ⟨j,lt⟩
    simpa [proper,profile,lt,peak] using e
  rw [view_iff]
  apply probe_eq (by simp [tail])
  refine ⟨fun j b => p x y (fun t => h [.threshold t] (by simp)) j (by omega),?_⟩
  intro k v j b c
  let f : Fin n := ⟨i+k,by omega⟩
  have e := p (touch x f v) (touch y f v) (fun t => h [.set f v,.threshold t] (by simp)) j (by omega)
  simpa only [tail,touch,change,f,Vector.toList_set,←List.set_drop] using e

theorem proper_of_view (h : view i x = view i y) : proper i x = proper i y := by
  funext j
  simp only [proper,profile,ite_eq_left j.isLt]
  exact seen_high (by simp [tail]) (view_iff.mp h) j (by simp [tail])

def indexKey (i : Nat) (a : ℤ) (x : Input n) :=
  (view i x,mode (n-i) (x.threshold-a))

theorem read_index (hi : i ≤ n) (h : indexKey i a x = indexKey i a y) :
    stopAt i a x = stopAt i a y := by
  obtain ⟨p,m⟩ := Prod.mk.injEq .. |>.mp h
  have e := proper_of_view p
  have g := steps_eq_of_mode hi e m
  exact congrArg (i+·) g

theorem index_stable (hi : i ≤ n) (a : ℤ) : Stable change (stopAt i a) (@indexKey n i a) where
  read := by intro s t h;exact read_index hi h
  next e := by
    intro x y h
    obtain ⟨p,m⟩ := Prod.mk.injEq .. |>.mp h
    cases e with
    | threshold t => exact Prod.ext p rfl
    | set j z =>
      apply Prod.ext _ m
      change view i _ = view i _
      rw [view_iff]
      have seen := view_iff.mp p
      simp only [change,tail,Vector.toList_set,List.drop_set]
      split
      · exact seen
      · exact seen_set (xs:=tail i x) (ys:=tail i y) (by simp [tail]) seen _ _

theorem index_edits (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    answers change (stopAt i a) x = answers change (stopAt i a) y ↔
      indexKey i a x = indexKey i a y := by
  refine ⟨fun h => ?_,fun h => (index_stable hi a).least h⟩
  have k : ProbeTwo i a x y := fun es _ => congrFun h es
  exact Prod.ext (recover_view hi k) (recover_index_mode hi k)

theorem trimmed (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    answers change (stopAt i a) x = answers change (stopAt i a) y ↔
      trim (tail i x) = trim (tail i y) ∧
        mode (n-i) (x.threshold-a) = mode (n-i) (y.threshold-a) := by
  rw [index_edits hi]
  simp only [indexKey,Prod.mk.injEq,view_iff,seen_iff_trim (xs:=tail i x) (ys:=tail i y) (by simp [tail])]

def requestKey (i : Nat) (a : ℤ) (x : Input n) := (stopAt i a x,proper i x)

theorem request_iff (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    answers ask (stopAt i a) x = answers ask (stopAt i a) y ↔
      requestKey i a x = requestKey i a y := by
  have ok : Stable (@ask n) (stopAt i a) (requestKey i a) := by
    constructor
    · intro x y h;exact congrArg Prod.fst h
    · intro t x y h
      have p : proper i x = proper i y := congrArg Prod.snd h
      exact Prod.ext (congrArg (i+·) ((index_iff hi a x y).mpr p t)) p
  exact ⟨fun h => Prod.ext (congrFun h []) ((index_iff hi a x y).mp
    (fun t => Nat.add_left_cancel (congrFun h [t]))),fun h => ok.least h⟩

theorem two_enough (hi : i ≤ n) (h : ProbeTwo i a x y) :
    answers change (stopAt i a) x = answers change (stopAt i a) y :=
  (index_edits hi a x y).mpr (Prod.ext (recover_view hi h) (recover_index_mode hi h))

theorem one_enough (hi : i ≤ n)
    (h : ∀ ts : List ℤ, ts.length ≤ 1 → answers ask (stopAt i a) x ts = answers ask (stopAt i a) y ts) :
    answers ask (stopAt i a) x = answers ask (stopAt i a) y :=
  (request_iff hi a x y).mpr (Prod.ext (h [] (by simp))
    ((index_iff hi a x y).mp (fun t => Nat.add_left_cancel (h [t] (by simp)))))

end Resources.SignedHit

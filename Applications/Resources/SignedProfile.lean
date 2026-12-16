import Applications.Resources.SignedHit
import Applications.Incremental.Future
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Exact information visible through threshold requests and changes
to signed contributions. The endpoint observes the final sum. -/
namespace Resources.SignedHit
open Incremental.Future Sequences.OrderedSummary
variable {n i : Nat} {x y : Input n} {a : ℤ}

/-- At and beyond the end the observation uses the sum, even after a fall. -/
def profile (i : Nat) (x : Input n) (j : Nat) : ℤ :=
  if j < n-i then (summary weight ((tail i x).take j)).high else (tail i x).sum

theorem within {xs : List ℤ} {t : ℤ} {z : Answer} (h : Fits xs t z) {j : Nat}
    (lt : j < xs.length) : z.steps ≤ j ↔ t ≤ (summary weight (xs.take j)).high := by
  obtain ⟨b,e,l,k⟩ := h
  constructor
  · intro le
    have g := upper (xs.take j) z.steps
    rw [List.take_take,min_eq_left le] at g
    omega
  · intro g
    obtain ⟨p,bp,u⟩ := attained (xs.take j)
    rw [List.length_take,min_eq_left lt.le] at bp
    rw [List.take_take,min_eq_left bp] at u
    by_contra! gt
    have := k p (by omega)
    omega

theorem amount_profile (hi : i ≤ n) (a : ℤ) (x : Input n) :
    (fresh i a x).amount = profile i x (fresh i a x).steps := by
  have h := fresh_spec hi a x
  let z := fresh i a x
  have len : (tail i x).length = n-i := by simp [tail]
  change z.amount = profile i x z.steps
  unfold profile
  split
  · rename_i lt
    obtain ⟨b,e,l,k⟩ := h
    have g := upper ((tail i x).take z.steps) z.steps
    rw [List.take_take,min_self] at g
    obtain ⟨p,bp,u⟩ := attained ((tail i x).take z.steps)
    rw [List.length_take] at bp
    rw [List.take_take,min_eq_left (by omega)] at u
    by_cases d : p < z.steps
    · have := k p d
      dsimp [z] at *
      omega
    · rw [show p = z.steps by omega] at u
      exact e.trans u
  · rename_i ge
    have le := h.1
    change z.steps ≤ _ at le
    have e := h.2.1
    change z.amount = ((tail i x).take z.steps).sum at e
    rwa [List.take_of_length_le (by omega)] at e

def ask (x : Input n) (t : ℤ) := change x (.threshold t)

theorem cut (hi : i ≤ n) (a : ℤ) (x : Input n) (t : ℤ) {j : Nat} (lt : j < n-i) :
    (fresh i a (ask x t)).steps ≤ j ↔ t-a ≤ profile i x j := by
  rw [profile,ite_eq_left lt]
  exact within (fresh_spec hi a _) (by simpa [tail] using lt)

def proper (i : Nat) (x : Input n) (j : Fin (n-i)) := profile i x j

theorem index_iff (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    (∀ t, (fresh i a (ask x t)).steps = (fresh i a (ask y t)).steps) ↔
      proper i x = proper i y := by
  constructor
  · intro eq
    funext j
    have e (t : ℤ) : t-a ≤ profile i x j ↔ t-a ≤ profile i y j := by
      rw [← cut hi a x _ j.isLt,eq,cut hi a y _ j.isLt]
    have := e (a+profile i x j)
    have := e (a+profile i y j)
    unfold proper
    omega
  · intro h t
    have bx := (fresh_spec hi a (ask x t)).1
    have byy := (fresh_spec hi a (ask y t)).1
    simp only [tail,List.length_drop,Vector.length_toList] at bx byy
    have g (j : Nat) (l : j < n-i) :=
      (cut hi a x t l).trans ((show t-a ≤ profile i x j ↔ t-a ≤ profile i y j by
        rw [show profile i x j = profile i y j from congrFun h ⟨j,l⟩]).trans (cut hi a y t l).symm)
    apply le_antisymm
    · by_cases e : (fresh i a (ask y t)).steps < n-i
      · exact (g _ e).mpr le_rfl
      · omega
    · by_cases e : (fresh i a (ask x t)).steps < n-i
      · exact (g _ e).mp le_rfl
      · omega

theorem all_targets (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    (∀ t, meaning i a (ask x t) = meaning i a (ask y t)) ↔ profile i x = profile i y := by
  have len (z : Input n) : (tail i z).length = n-i := by simp [tail]
  constructor
  · intro all
    funext j
    have eq (t : ℤ) : (fresh i a (ask x t)).steps = (fresh i a (ask y t)).steps :=
      Nat.add_left_cancel (congrArg Prod.fst (all t))
    by_cases lt : j < n-i
    · exact congrFun ((index_iff hi a x y).mp eq) ⟨j,lt⟩
    · let t := a+1+(summary weight (tail i x)).high
      have b := fresh_spec hi a (ask x t)
      have final : n-i ≤ (fresh i a (ask x t)).steps := by
        have e := upper (tail i x) (fresh i a (ask x t)).steps
        obtain ⟨_,q,h,_⟩ := b
        change _ = ((tail i x).take _).sum at q
        change _ = (tail i x).length ∨ t-a ≤ _ at h
        rw [len] at h
        unfold t at *
        omega
      have e := congrArg Prod.snd (all t)
      simp only [meaning,out,amount_profile hi,profile,← eq,
        Nat.not_lt.mpr final,ite_false] at e
      simp only [profile,lt,ite_false]
      exact add_left_cancel e
  · intro h t
    have eq := (index_iff hi a x y).mpr (by funext j; unfold proper; rw [h]) t
    have p : profile i (ask x t) = profile i (ask y t) := h
    simp only [meaning,out,amount_profile hi,p,eq]

def thresholdKey (i : Nat) (a : ℤ) (x : Input n) := (meaning i a x,profile i x)

theorem threshold_iff (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    answers ask (meaning i a) x = answers ask (meaning i a) y ↔
      thresholdKey i a x = thresholdKey i a y := by
  have ok : Stable (@ask n) (meaning i a) (thresholdKey i a) := by
    constructor
    · intro x y h; exact congrArg Prod.fst h
    · intro t x y h
      have p : profile i x = profile i y := congrArg Prod.snd h
      exact Prod.ext ((all_targets hi a x y).mpr p t) p
  exact ⟨fun h => Prod.ext (congrFun h []) ((all_targets hi a x y).mp
    (fun t => congrFun h [t])),fun h => ok.least h⟩

def touch (x : Input n) (j : Fin n) (v : ℤ) := change x (.set j v)

theorem erased {xs : List ℤ} {j : Nat} (b : j < xs.length) :
    (xs.set j 0).sum + xs[j] = xs.sum := by
  have h := congrArg List.sum (List.set_getElem_self b)
  rw [List.sum_set,ite_eq_left b] at h
  rw [List.sum_set,ite_eq_left b]
  omega

def SameTwo (i : Nat) (a : ℤ) (x y : Input n) :=
  ∀ es : List (Edit n), es.length ≤ 2 →
    answers change (meaning i a) x es = answers change (meaning i a) y es

theorem recover (hi : i ≤ n) (h : SameTwo i a x y) : tail i x = tail i y := by
  have total {s t : Input n} (g : ∀ k, meaning i a (ask s k) = meaning i a (ask t k)) :
      (tail i s).sum = (tail i t).sum := by
    simpa [profile] using congrFun ((all_targets hi a _ _).mp g) (n-i)
  have sum := total (s := x) (t := y) (fun k => h [.threshold k] (by simp))
  refine List.ext_getElem (by simp [tail]) (fun j hj hk => ?_)
  have lt : i+j < n := by simp [tail] at hj; omega
  let p : Fin n := ⟨i+j,lt⟩
  have m := total (s := touch x p 0) (t := touch y p 0)
    (fun k => h [.set p 0,.threshold k] (by simp))
  change ((x.rows.set (i+j) 0).toList.drop i).sum =
    ((y.rows.set (i+j) 0).toList.drop i).sum at m
  rw [Vector.toList_set,Vector.toList_set,←List.set_drop,←List.set_drop] at m
  change ((tail i x).set j 0).sum = ((tail i y).set j 0).sum at m
  have := erased hj
  have := erased hk
  omega

def mode (m : Nat) (t : ℤ) : ℤ :=
  if m = 0 ∨ t ≤ 0 then 0 else if m = 1 then 1 else t

def editKey (i : Nat) (a : ℤ) (x : Input n) :=
  (tail i x, mode (n-i) (x.threshold-a))

theorem at_zero (hi : i ≤ n) (a : ℤ) (x : Input n) (lt : 0 < n-i) :
    (fresh i a x).steps ≤ 0 ↔ x.threshold-a ≤ 0 := by
  simpa [profile,lt] using! cut hi a x x.threshold (j := 0) lt

theorem one_test (hi : i ≤ n) (a : ℤ) (x : Input n) (lt : 1 < n-i) (v : ℤ) (pos : 0 < v) :
    (fresh i a (touch x ⟨i,by omega⟩ v)).steps ≤ 1 ↔ x.threshold-a ≤ v := by
  let j : Fin n := ⟨i,by omega⟩
  have b : 0 < (tail i x).length := by simp [tail];omega
  have eq : (tail i (touch x j v)).take 1 = [v] := by
    change (((x.rows.set i v).toList).drop i).take 1 = _
    rw [Vector.toList_set,List.drop_set,ite_eq_right (lt_irrefl _),Nat.sub_self]
    change ((tail i x).set 0 v).take 1 = _
    rw [List.set_eq_take_append_cons_drop,ite_eq_left b]
    rfl
  have g := cut hi a (touch x j v) x.threshold lt
  rw [profile,ite_eq_left lt,eq,summary_singleton] at g
  simpa only [weight,max_eq_right pos.le] using! g

def stopAt (i : Nat) (a : ℤ) (x : Input n) := i+(fresh i a x).steps

def ProbeTwo (i : Nat) (a : ℤ) (x y : Input n) :=
  ∀ es : List (Edit n), es.length ≤ 2 →
    answers change (stopAt i a) x es = answers change (stopAt i a) y es

theorem recover_index_mode (hi : i ≤ n) (h : ProbeTwo i a x y) :
    mode (n-i) (x.threshold-a) = mode (n-i) (y.threshold-a) := by
  by_cases e : n-i = 0
  · simp [mode,e]
  have cur : (fresh i a x).steps = (fresh i a y).steps :=
    Nat.add_left_cancel (h [] (by simp))
  have g : x.threshold-a ≤ 0 ↔ y.threshold-a ≤ 0 := by
    rw [← at_zero hi a x (by omega),cur,at_zero hi a y (by omega)]
  by_cases b : x.threshold-a ≤ 0
  · simp [mode,b,g.mp b]
  have d := mt g.mpr b
  by_cases u : n-i = 1
  · simp [mode,b,d,u]
  have test (v : ℤ) (p : 0 < v) : x.threshold-a ≤ v ↔ y.threshold-a ≤ v := by
    let j : Fin n := ⟨i,by omega⟩
    have z : (fresh i a (touch x j v)).steps = (fresh i a (touch y j v)).steps :=
      Nat.add_left_cancel (h [.set j v] (by simp))
    rw [← one_test hi a x (by omega) v p,z,one_test hi a y (by omega) v p]
  have := test (x.threshold-a) (by omega)
  have := test (y.threshold-a) (by omega)
  simp [mode,e,b,d,u]
  omega

theorem recover_mode (hi : i ≤ n) (h : SameTwo i a x y) :
    mode (n-i) (x.threshold-a) = mode (n-i) (y.threshold-a) := by
  exact recover_index_mode hi (fun es l => congrArg Prod.fst (h es l))

theorem steps_eq_of_mode (hi : i ≤ n) (e : proper i x = proper i y)
    (m : mode (n-i) (x.threshold-a) = mode (n-i) (y.threshold-a)) :
    (fresh i a x).steps = (fresh i a y).steps := by
  have b (z : Input n) : (fresh i a z).steps ≤ n-i := by
    simpa [tail] using (fresh_spec hi a z).1
  have bx := b x
  have byy := b y
  by_cases t : n-i = 0
  · omega
  have u := at_zero hi a x (by omega)
  have v := at_zero hi a y (by omega)
  by_cases q : x.threshold = y.threshold
  · have z := (index_iff hi a x y).mpr e x.threshold
    rw [show ask x x.threshold = x from rfl,q] at z
    exact z
  unfold mode at m
  split_ifs at m <;> omega

theorem key_read (hi : i ≤ n) (h : editKey i a x = editKey i a y) :
    meaning i a x = meaning i a y := by
  obtain ⟨p,m⟩ := Prod.mk.injEq .. |>.mp h
  have e : profile i x = profile i y := by funext j; simp [profile,p]
  have g := steps_eq_of_mode hi (x := x) (y := y) (by funext j; unfold proper; rw [e]) m
  simp only [meaning,out,amount_profile hi,e,g]

theorem key_stable (hi : i ≤ n) (a : ℤ) : Stable change (meaning i a) (@editKey n i a) where
  read := by intro s t h; exact key_read hi h
  next e := by
    intro x y h
    obtain ⟨p,m⟩ := Prod.mk.injEq .. |>.mp h
    cases e with
    | threshold t => exact Prod.ext p rfl
    | set j z =>
      apply Prod.ext _ m
      unfold tail at p
      simp only [editKey,change,tail,Vector.toList_set,List.drop_set,p]

theorem edits_iff (hi : i ≤ n) (a : ℤ) (x y : Input n) :
    answers change (meaning i a) x = answers change (meaning i a) y ↔
      editKey i a x = editKey i a y :=
  ⟨fun h => Prod.ext (recover hi (fun es _ => congrFun h es))
    (recover_mode hi (fun es _ => congrFun h es)),fun h => (key_stable hi a).least h⟩

theorem two_suffice (hi : i ≤ n) (h : SameTwo i a x y) :
    answers change (meaning i a) x = answers change (meaning i a) y :=
  (edits_iff hi a x y).mpr (Prod.ext (recover hi h) (recover_mode hi h))

open Incremental

abbrev requests (n : Nat) : ChangeObj := ⟨Input n,ℤ,ask⟩

theorem retained_threshold (hi : i ≤ n)
    {r : Stateful.Ops (requests n) (replacement (Nat × ℤ))}
    {v : Input n → r.State → Prop} (laws : Stateful.Laws (meaning i a) r v)
    {s : r.State} (hx : v x s) (hy : v y s) :
    thresholdKey i a x = thresholdKey i a y :=
  (threshold_iff hi a x y).mp (shared_state laws hx hy)

theorem retained_edits (hi : i ≤ n)
    {r : Stateful.Ops (changes n) (replacement (Nat × ℤ))}
    {v : Input n → r.State → Prop} (laws : Stateful.Laws (meaning i a) r v)
    {s : r.State} (hx : v x s) (hy : v y s) :
    editKey i a x = editKey i a y :=
  (edits_iff hi a x y).mp (shared_state laws hx hy)

theorem one_request (hi : i ≤ n)
    (h : ∀ ts : List ℤ, ts.length ≤ 1 →
      answers ask (meaning i a) x ts = answers ask (meaning i a) y ts) :
    answers ask (meaning i a) x = answers ask (meaning i a) y :=
  (threshold_iff hi a x y).mpr (Prod.ext (h [] (by simp))
    ((all_targets hi a _ _).mp (fun t => h [t] (by simp))))

end Resources.SignedHit

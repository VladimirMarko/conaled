import Applications.Incremental.Future

/-! A finite store admits arbitrary assignments to independent positions.
For each retained value, test every common choice of its surroundings. -/
namespace Incremental.Coordinates
variable {I A B : Type} [DecidableEq I] (f : (I → A) → B)

abbrev Cell (I A : Type) := I × A

def write (x : I → A) (a : Cell I A) := Function.update x a.1 a.2

/-- The observer sees the common context with the original value at i. -/
def response (x : I → A) (i : I) (c : I → A) := f (Function.update c i (x i))

theorem replace_coordinates (x y : I → A) (h : response f x = response f y)
    (l : List I) (agree : ∀ i, i ∉ l → x i = y i) : f x = f y := by
  induction l generalizing x with
  | nil => rw [show x = y from funext fun i => agree i (by simp)]
  | cons i l ih =>
    let z := Function.update x i (y i)
    have e := congrFun (congrFun h i) x
    simp only [response,Function.update_eq_self] at e
    refine e.trans (ih z ?_ ?_)
    · funext j c
      by_cases d : j = i
      · simp [response,z,d]
      · simpa [response,z,d] using congrFun (congrFun h j) c
    · intro j out
      by_cases d : j = i
      · simp [z,d]
      · simpa [z,d] using agree j (by simp [d,out])

theorem stable (l : List I) (covers : ∀ i, i ∈ l) : Future.Stable write f (response f) where
  read x y h := replace_coordinates f x y h l (fun i h => (h (covers i)).elim)
  next a x y h := by
    funext i c
    by_cases d : i = a.1
    · simp [response,write,d]
    · simpa [response,write,d] using congrFun (congrFun h i) c

/-- Write every listed coordinate except i. -/
def contextWrites (i : I) (c : I → A) (l : List I) : List (Cell I A) :=
  (l.filter (· != i)).map fun j => (j,c j)

theorem contextWrites_eq (i : I) (c : I → A) (l : List I) (x : I → A) (j : I) :
    (contextWrites i c l).foldl write x j = if j ≠ i ∧ j ∈ l then c j else x j := by
  induction l generalizing x with
  | nil => simp [contextWrites]
  | cons a l ih =>
    by_cases h : a = i
    · subst a
      rw [show contextWrites i c (i::l) = contextWrites i c l by simp [contextWrites],ih]
      simp only [List.mem_cons]; split_ifs <;> grind
    · rw [show contextWrites i c (a::l) = (a,c a)::contextWrites i c l by
          simp [contextWrites,h],List.foldl_cons,ih]
      simp only [List.mem_cons,write,Function.update_apply]
      split_ifs <;> grind

/-- A witness uses fewer writes than the length of a covering list.
Use a listing without repetitions to get the bound in terms of cardinality. -/
theorem short_iff (l : List I) (covers : ∀ i, i ∈ l) (x y : I → A) :
    (∀ es : List (Cell I A), es.length < l.length →
      Future.answers write f x es = Future.answers write f y es) ↔
    response f x = response f y := by
  refine ⟨fun h => ?_,fun h es _ => congrFun ((stable f l covers).least h) es⟩
  funext i c
  have e (z : I → A) : (contextWrites i c l).foldl write z =
      Function.update c i (z i) := by
    funext j
    by_cases d : j = i <;> simp [contextWrites_eq,d,covers]
  change f _ = f _
  rw [← e,← e]
  apply h
  rw [contextWrites, List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨i,covers i,by simp⟩

theorem answers_iff (l : List I) (covers : ∀ i, i ∈ l) (x y : I → A) :
    Future.answers write f x = Future.answers write f y ↔ response f x = response f y :=
  ⟨fun h => (short_iff f l covers x y).mp fun es _ => congrFun h es,
    fun h => (stable f l covers).least h⟩

abbrev store (I A : Type) [DecidableEq I] : ChangeObj := ⟨I → A,Cell I A,write⟩

/-- Even history-dependent states can identify inputs only when they
agree in every single-coordinate context. -/
theorem necessary (l : List I) (covers : ∀ i, i ∈ l) {C : ChangeObj} {f : (I → A) → C.X}
    {r : Stateful.Ops (store I A) C} {Valid : (I → A) → r.State → Prop}
    (h : Stateful.Laws f r Valid) {x y : I → A} {s : r.State}
    (hx : Valid x s) (hy : Valid y s) :
    response f x = response f y :=
  (answers_iff f l covers _ _).mp (Future.shared_state h hx hy)

end Incremental.Coordinates

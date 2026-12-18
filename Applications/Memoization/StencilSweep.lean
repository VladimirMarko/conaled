import Applications.Memoization.OrderedSweep
import Applications.Memoization.Stencil

/-! # Stencil selection with at most one saved input value -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Memoization.Stencil
open OrderedSweep
universe u
variable {α : Type u} {r : Nat}

inductive Plan (r : Nat)
  | fresh
  | reuse (save : Option (Fin r))
  deriving Repr, DecidableEq

def accepts (save : Option (Fin r)) (next : Fin r → Fin r) : Bool :=
  (List.finRange r).all fun i => decide (i ≤ next i ∨ save = some (next i))

/-- A saved source result requires a separate output. Otherwise try
the first backward dependency and check every edge against it. -/
def choose (keep : Bool) (next : Fin r → Fin r) : Plan r :=
  if keep then .fresh else
  let save := ((List.finRange r).find? fun i => decide (next i < i)).map next
  if accepts save next then .reuse save else .fresh

theorem permission {keep : Bool} {next : Fin r → Fin r} {save : Option (Fin r)}
    (h : choose keep next = .reuse save) :
    keep = false ∧ ∀ i, i ≤ next i ∨ save = some (next i) := by
  unfold choose at h
  split at h
  · contradiction
  next hk =>
    dsimp only at h
    split at h
    · rename_i he
      cases h
      exact ⟨by simp_all,fun i => of_decide_eq_true ((List.all_eq_true.mp he) i (List.mem_finRange i))⟩
    contradiction

/-- Complete for the chosen discipline of saving at most one fixed
backward target. A different iteration order may need fewer saves. -/
theorem reuse_iff (keep : Bool) (next : Fin r → Fin r) :
    (∃ save, choose keep next = .reuse save) ↔
      keep = false ∧ ∃ save : Option (Fin r), ∀ i, i ≤ next i ∨ save = some (next i) := by
  constructor
  · rintro ⟨save,h⟩
    exact ⟨(permission h).1,save,(permission h).2⟩
  rintro ⟨rfl,save,h⟩
  let first := (List.finRange r).find? fun i => decide (next i < i)
  have ok : accepts (first.map next) next = true := by
    apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    by_cases hi : i ≤ next i
    · exact Or.inl hi
    have hl := (h i).resolve_left hi
    right
    cases he : first with
    | none =>
      have hn := List.find?_eq_none.mp he i (List.mem_finRange _)
      exact False.elim (hn (decide_eq_true (by omega)))
    | some j =>
      have ho := List.find?_some he
      have hj : next j < j := of_decide_eq_true ho
      exact ((h j).resolve_left (by omega)).symm.trans hl
  exact ⟨first.map next,by simp only [choose,Bool.false_eq_true,↓reduceIte]; rw [ite_eq_left ok]⟩

def overwrite (combine : α → α → α) (next : Fin r → Fin r)
    (save : Option (Fin r)) (x : Vector α r) :=
  let cached := save.map fun j => (j,x.get j)
  sweep (fun i y =>
    let j := next i
    let b := match cached with
      | none => y.get j
      | some (k,a) => if k = j then a else y.get j
    combine (y.get i) b) x

theorem overwrite_eq (combine : α → α → α) (next : Fin r → Fin r)
    (save : Option (Fin r)) (x : Vector α r)
    (hs : ∀ i, i ≤ next i ∨ save = some (next i)) :
    overwrite combine next save x = Vector.ofFn (fun i => combine (x.get i) (x.get (next i))) := by
  apply sweep_eq
  intro i y h
  dsimp only
  rw [h i (Nat.le_refl _)]
  cases save with
  | none =>
    have hi := (hs i).resolve_right (by simp)
    simp [h _ hi]
  | some k =>
    by_cases he : k = next i
    · simp [he]
    have hi := (hs i).resolve_right (by simp [he])
    simp [he,h _ hi]

variable (combine : α → α → α) (next : Fin r → Fin r)

/-- Observe the new table and optionally retain the original too. -/
def run (keep : Bool) (x : Vector α r) : Vector α r × Option (Vector α r) :=
  match choose keep next with
  | .fresh => (Vector.ofFn (step combine next x.get),if keep then some x else none)
  | .reuse save => (overwrite combine next save x,none)

theorem run_eq (keep : Bool) (x : Vector α r) :
    run combine next keep x =
      (Vector.ofFn (step combine next x.get),if keep then some x else none) := by
  unfold run
  split
  · rfl
  next save h =>
    obtain ⟨hk,hs⟩ := permission h
    rw [overwrite_eq _ _ _ _ hs,hk]
    rfl

/-- Plan once for all iterations on this neighbour map. -/
def iterate (x : Fin r → α) (depth : Nat) :=
  let plan := choose false next
  let update := fun y : Vector α r =>
    match plan with
    | .fresh => Vector.ofFn (step combine next y.get)
    | .reuse save => overwrite combine next save y
  Nat.repeat update depth (Vector.ofFn x)

theorem iterate_eq (x : Fin r → α) (depth : Nat) :
    iterate combine next x depth = stored combine next x depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    unfold iterate at *
    dsimp only at *
    rw [Nat.repeat,ih,stored]
    split
    · rfl
    next save h => exact overwrite_eq _ _ _ _ (permission h).2

end Applications.Memoization.Stencil

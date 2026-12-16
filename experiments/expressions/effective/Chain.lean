import Behavior

namespace Supplier

/-- A reached call names a prior row. Calls may share or repeat targets.
The finite inventory of leaves is the trust boundary. -/
inductive Body
  | leaf (a : Atom)
  | call (to : Nat)
  | seq (first next : Nat)
  | unknown
  deriving Repr

abbrev Program := List Body

/-- Evaluate independently with a stack depth bound, without checking rank. -/
def execute (p : Program) : Nat → Nat → Result → Option Result
  | 0, _, _ => none
  | k+1, i, r => match p[i]? with
    | some (.leaf a) => some (step r a)
    | some (.call j) => execute p k j r
    | some (.seq j l) => (execute p k j r).bind (execute p k l)
    | _ => none

def expand (p : Program) : Nat → Nat → Option (List Atom)
  | 0, _ => none
  | k+1, i => match p[i]? with
    | some (.leaf a) => some [a]
    | some (.call j) => if j < i then expand p k j else none
    | some (.seq j l) =>
      if j < i ∧ l < i then do
        let left ← expand p k j
        let right ← expand p k l
        return left ++ right
      else none
    | _ => none

theorem realizes {p : Program} {k i : Nat} {xs : List Atom}
    (h : expand p k i = some xs) (r : Result) :
    execute p k i r = some (xs.foldl step r) := by
  induction k generalizing i xs r with
  | zero => simp [expand] at h
  | succ k ih =>
    rw [expand] at h
    rw [execute]
    cases eq : p[i]? with
    | none => simp [eq] at h
    | some b =>
      cases b with
      | unknown => simp [eq] at h
      | leaf a =>
        simp [eq] at h
        subst xs
        rfl
      | call j =>
        simp [eq] at h
        exact ih h.2 r
      | seq j l =>
        cases a : expand p k j <;> cases b : expand p k l <;> simp [eq,a,b] at h
        rcases h with ⟨_,rfl⟩
        simp [ih a,ih b,List.foldl_append]

/-- Both the explained chain and decoded chain must be supported.
They may have different intermediate calls. -/
def assess (p : Program) (root : Nat) (target : Program) (entry : Nat) :
    Option Summary := do
  let source ← expand p p.length root
  let code ← expand target target.length entry
  if summarize source = summarize code then some (summarize code) else none

def applyRoot (p : Program) (root : Nat) (w : WordVM.Bits) :=
  execute p p.length root ⟨w,0⟩

theorem agreement {p q : Program} {i j : Nat} {s : Summary}
    (ok : assess p i q j = some s) (w : WordVM.Bits) :
    applyRoot p i w = some (s.atWord w) ∧
    applyRoot q j w = some (s.atWord w) := by
  unfold assess at ok
  cases a : expand p p.length i <;> cases b : expand q q.length j <;> simp [a,b] at ok
  obtain ⟨eq,rfl⟩ := ok
  unfold applyRoot
  rw [realizes a, realizes b]
  rw [← run,← run,exact_run,exact_run,eq]
  exact ⟨rfl,rfl⟩

private theorem unsupported :
    assess [.unknown,.leaf .drop,.seq 0 1] 2 [.leaf .drop] 0 = none := by decide

private theorem cyclic :
    assess [.call 0] 0 [.leaf .keep] 0 = none := by decide

private theorem public_boundary :
    let p : Program := [.leaf .flip,.call 0,.seq 1 1]
    assess p 2 [.leaf .keep] 0 = some ⟨.same,0⟩ ∧
      assess p 1 [.leaf .keep] 0 = none := by decide

end Supplier

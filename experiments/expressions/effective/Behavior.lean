import WordVM

namespace Supplier
open WordVM

/-- An explicit trust boundary for reached code. A notice emits one
fixed line. Neither arbitrary externs nor missing bodies have an atom. -/
inductive Atom
  | keep | appendEmpty | flip | drop | notice
  deriving DecidableEq, Repr

structure Result where
  saved : Bits
  lines : Nat
  deriving DecidableEq, Repr

def step (r : Result) : Atom → Result
  | .keep => r
  | .appendEmpty => {r with saved := r.saved ++ []}
  | .flip => {r with saved := r.saved.reverse}
  | .drop => {r with saved := []}
  | .notice => {r with lines := r.lines + 1}

inductive Transform
  | same | backwards | erase
  deriving DecidableEq, Repr

def Transform.apply : Transform → Bits → Bits
  | .same => id
  | .backwards => List.reverse
  | .erase => fun _ => []

def Transform.flip : Transform → Transform
  | .same => .backwards
  | .backwards => .same
  | .erase => .erase

structure Summary where
  output : Transform
  lines : Nat
  deriving DecidableEq, Repr

def update (s : Summary) : Atom → Summary
  | .keep | .appendEmpty => s
  | .flip => {s with output := s.output.flip}
  | .drop => {s with output := .erase}
  | .notice => {s with lines := s.lines + 1}

def Summary.atWord (s : Summary) (w : Bits) : Result := ⟨s.output.apply w,s.lines⟩

theorem fold (xs : List Atom) (s : Summary) (w : Bits) :
    (xs.foldl update s).atWord w = xs.foldl step (s.atWord w) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    cases s with
    | mk t n =>
      cases t <;> cases a <;> simp [update,Summary.atWord,step,Transform.apply,Transform.flip]

def summarize (xs : List Atom) := xs.foldl update ⟨.same,0⟩

def run (xs : List Atom) (w : Bits) := xs.foldl step ⟨w,0⟩

theorem exact_run (xs : List Atom) (w : Bits) :
    run xs w = (summarize xs).atWord w := (fold xs ⟨.same,0⟩ w).symm

theorem values (xs : List Atom) : (summarize xs).output = .same ↔
    ∀ w, (run xs w).saved = w := by
  constructor
  · intro h w
    rw [exact_run]
    simp [Summary.atWord,h,Transform.apply]
  · intro h
    specialize h [true,false]
    rw [exact_run] at h
    cases e : (summarize xs).output <;> simp [Summary.atWord,e,Transform.apply] at h ⊢

theorem process (xs : List Atom) : summarize xs = ⟨.same,0⟩ ↔
    ∀ w, run xs w = ⟨w,0⟩ := by
  constructor
  · intro h w
    rw [exact_run,h]
    rfl
  · intro h
    have v := (values xs).mpr fun w => congrArg Result.saved (h w)
    have l := congrArg Result.lines (h [])
    rw [exact_run] at l
    change (summarize xs).lines = 0 at l
    rw [← v,← l]

private theorem visible :
    (∀ w, (run [.notice] w).saved = w) ∧ ¬ (∀ w, run [.notice] w = ⟨w,0⟩) := by
  rw [← values,← process]
  decide

end Supplier

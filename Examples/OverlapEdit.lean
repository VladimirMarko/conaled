import Examples.OverlapSource

/-! Keep the shared labels of a comparison while changing permission
for at most one pair. Check a named reason against both source files. -/

namespace SquareKit.FiniteTheory.Comparison.Overlap

structure Edit (b : Block) where
  veto : Option (Fin b.xs.length × Fin b.ys.length)

namespace Edit
variable {b : Block} (e : Edit b)

def grid : Grid :=
  match e.veto with
  | none => b.groups.grid
  | some (x,y) => b.groups.grid.set (finProdFinEquiv (x,y)).val 0

def Allows (x : Fin b.xs.length) (y : Fin b.ys.length) :=
  b.groups.Shares x y ∧ e.veto ≠ some (x,y)

theorem cell (x : Fin b.xs.length) (y : Fin b.ys.length) :
    e.grid[x.val*b.ys.length + y.val]?.getD 0 = 1 ↔ e.Allows x y := by
  let pos := finProdFinEquiv (x,y)
  have h : x.val*b.ys.length + y.val = pos.val := by
    rw [finProdFinEquiv_apply_val]
    exact (Nat.add_comm _ _).trans (congrArg (y.val + ·) (Nat.mul_comm _ _))
  have c := b.groups.cell x y
  rw [h] at c ⊢
  unfold grid Allows
  cases e.veto with
  | none => simpa using c
  | some p =>
    rcases p with ⟨u,v⟩
    by_cases eq : (u,v) = (x,y)
    · cases eq
      simp [List.getElem?_set, pos]
      split <;> decide
    · have ne : (finProdFinEquiv (u,v)).val ≠ pos.val :=
        fun ex => eq (finProdFinEquiv.injective (Fin.ext ex))
      simp only [List.getElem?_set, ite_eq_right ne, ne_eq, Option.some.injEq, eq, not_false_eq_true, and_true]
      exact c

def undo : Edit b := ⟨none⟩

theorem undo_cell (x : Fin b.xs.length) (y : Fin b.ys.length) :
    (undo (b := b)).grid[x.val*b.ys.length + y.val]?.getD 0 = 1 ↔ b.groups.Shares x y :=
  b.groups.cell x y

end Edit

def Block.Reason (b : Block) (x : Fin b.xs.length) (y : Fin b.ys.length) (label : String) :=
  label ∈ b.groups.left x ∧ label ∈ b.groups.right y

inductive Status where
  | allowed
  | suppressed
  deriving DecidableEq, Repr

structure Observation where
  name : String
  x : Nat
  y : Nat
  label : String
  status : Status

def Edit.Shows {b : Block} (e : Edit b) (o : Observation) : Prop :=
  if hx : o.x < b.xs.length then
    if hy : o.y < b.ys.length then
      b.name = o.name ∧ b.Reason ⟨o.x,hx⟩ ⟨o.y,hy⟩ o.label ∧
      (if e.veto = some (⟨o.x,hx⟩,⟨o.y,hy⟩) then Status.suppressed else .allowed) = o.status
    else False
  else False

instance {b : Block} (e : Edit b) (o : Observation) : Decidable (e.Shows o) := by
  unfold Edit.Shows Block.Reason
  split
  · split <;> infer_instance
  · infer_instance

theorem Edit.Shows.cell {b : Block} {e : Edit b} {o : Observation} (h : e.Shows o) :
    e.grid[o.x*b.ys.length + o.y]?.getD 0 = 1 ↔ o.status = .allowed := by
  unfold Shows at h
  split at h
  · rename_i hx
    split at h
    · rename_i hy
      obtain ⟨_,reason,status⟩ := h
      have a : b.groups.Shares ⟨o.x,hx⟩ ⟨o.y,hy⟩ := ⟨o.label,reason⟩
      rw [e.cell ⟨o.x,hx⟩ ⟨o.y,hy⟩, ← status]
      simp [Allows, a]
    · contradiction
  · contradiction

structure Patch where
  original : Expansion
  selected : Block
  edit : Edit selected

def Patch.matrix (d : Patch) : List Row :=
  let b := d.selected
  let row := ["relate",b.name,b.left,b.right] ++ d.edit.grid.map toString
  d.original.matrix.map fun r => if r = b.row then row else r

def header : List Row → Except String (Option (String × Nat × Nat) × List Row)
  | ("veto" :: _) :: ("veto" :: _) :: _ => throw "duplicate veto"
  | ["veto",name,x,y] :: rs => do return (some (name,← number x,← number y),rs)
  | ("veto" :: _) :: _ => throw "expected veto EDGE X Y"
  | rs => return (none,rs)

def patch (rs : List Row) (name : String) : Except String Patch := do
  let (v,tail) ← header rs
  let d ← expand tail
  let some b := d.blocks.find? (·.name == name) | throw "unknown group"
  let some (edge,x,y) := v | return ⟨d,b,.undo⟩
  unless edge = name do throw "expected observation on the edited group"
  if hx : x < b.xs.length then
    if hy : y < b.ys.length then
      return ⟨d,b,⟨some (⟨x,hx⟩,⟨y,hy⟩)⟩⟩
  throw "excluded pair out of range"

def Patch.Resolves (d : Patch) (q : Query) : Prop :=
  d.selected.left = q.left.name ∧ d.selected.right = q.right.name ∧
  d.selected.xs.length = q.left.n + 1 ∧ d.selected.ys.length = q.right.n + 1 ∧
  match q.path with
  | .direct a => a = d.edit.grid
  | .through .. => False

instance (d : Patch) (q : Query) : Decidable (d.Resolves q) := by
  unfold Patch.Resolves
  cases q.path <;> infer_instance

theorem Patch.Resolves.permission {d : Patch} {q : Query} {o : Observation}
    (r : d.Resolves q) (h : d.edit.Shows o) (x : Value q.left.n) (y : Value q.right.n)
    (hx : x.val = o.x) (hy : y.val = o.y) :
    q.path.relates x y ↔ o.status = .allowed := by
  obtain ⟨_,_,_,n,e⟩ := r
  cases p : q.path with
  | through => rw [p] at e; exact False.elim e
  | direct a =>
    rw [p] at e
    change a = d.edit.grid at e
    subst a
    rw [Path.relates, edge, hx, hy, ← n]
    exact h.cell

def Patch.Valid (d : Patch) (ms : List Row) (program : String) (o : Observation) : Prop :=
  d.matrix = ms ∧ d.edit.Shows o ∧
  (∀ b ∈ d.original.blocks, b.Resolved d.original.matrix program) ∧
  match requestRows ms o.name program ⟨0,0,0,0⟩ with
  | .error _ => False
  | .ok q => d.Resolves q

instance (d : Patch) (ms : List Row) (program : String) (o : Observation) :
    Decidable (d.Valid ms program o) := by
  unfold Patch.Valid
  cases requestRows ms o.name program ⟨0,0,0,0⟩ <;> infer_instance

def Observed (rs ms : List Row) (program : String) (o : Observation) : Prop :=
  match patch rs o.name with
  | .error _ => False
  | .ok d => d.Valid ms program o

instance (rs ms : List Row) (program : String) (o : Observation) :
    Decidable (Observed rs ms program o) := by
  unfold Observed
  cases patch rs o.name <;> infer_instance

structure Evidence (src matrix route program : String) (o : Observation) (s : Sample) (c : Claim) : Prop where
  observed : Observed (rows src) (rows matrix) program o
  result : Verified matrix route program s c

/-- Read the effect of a witnessed label off the selected *direct* edge.
The program claim in `result` may concern a longer path. -/
theorem Evidence.permission {src matrix route program : String} {o : Observation}
    {s : Sample} {c : Claim} (h : Evidence src matrix route program o s c) :
    ∃ q, request matrix o.name program ⟨0,0,0,0⟩ = .ok q ∧
      ∃ (x : Value q.left.n) (y : Value q.right.n),
        x.val = o.x ∧ y.val = o.y ∧ (q.path.relates x y ↔ o.status = .allowed) := by
  have v := h.observed
  unfold Observed at v
  cases ep : patch (rows src) o.name with
  | error _ => rw [ep] at v; contradiction
  | ok d =>
    rw [ep] at v
    change d.Valid (rows matrix) program o at v
    obtain ⟨_,showing,_,resolved⟩ := v
    cases eq : requestRows (rows matrix) o.name program ⟨0,0,0,0⟩ with
    | error _ => rw [eq] at resolved; contradiction
    | ok q =>
      rw [eq] at resolved
      change d.Resolves q at resolved
      have bound := showing
      unfold Edit.Shows at bound
      split at bound
      · rename_i hx
        split at bound
        · rename_i hy
          rw [resolved.2.2.1] at hx
          rw [resolved.2.2.2.1] at hy
          exact ⟨q,eq,⟨o.x,hx⟩,⟨o.y,hy⟩,rfl,rfl,resolved.permission showing _ _ rfl rfl⟩
        · contradiction
      · contradiction

theorem replay_edit {src matrix : String} {rs ms : List Row} {route program : String}
    {o : Observation} {s : Sample} {c : Claim} (a : rows src = rs) (b : rows matrix = ms)
    (e : Observed rs ms program o) (h : checkRows ms route program s c = true) :
    Evidence src matrix route program o s c :=
  ⟨by rw [a,b]; exact e, (checkRows_iff b ..).mp h⟩

end SquareKit.FiniteTheory.Comparison.Overlap

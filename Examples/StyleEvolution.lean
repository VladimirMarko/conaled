import Examples.StyleRetry

/-! A change from first to last matching binding. Query discovery and
the meanings of resolved values, target blocks and service calls stay fixed. -/
namespace StyleRepair.Publication.Evolution
open Shared

/-- Tail-first resolution counts every inspected binding. -/
def lastX : Scope → IR × Nat
  | [] => (none, 0)
  | (c,b) :: xs =>
    let r := lastX xs
    (r.1.or (if 'x' == c then some (.fixed b) else none), r.2 + 1)

theorem lastX_eq (xs : Scope) :
    lastX xs = (resolve (.lookup xs.reverse), xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c,b⟩
    simp only [lastX, ih, List.reverse_cons, List.length_cons, resolve, List.lookup_append]
    cases xs.reverse.lookup 'x' <;> cases h : 'x' == c <;> simp [List.lookup_cons, h, Option.or]

def resolveLast : Query → IR
  | .lookup xs => (lastX xs).1
  | q => resolve q

abbrev Values := List IR
def original (p : Program) : Values := (discover p).map resolve
def current (p : Program) : Values := (discover p).map resolveLast

def reversed (p : Program) : Program := { p with scope := p.scope.reverse }

theorem current_eq (p : Program) : current p = original (reversed p) := by
  simp only [original, current, discover, reversed, List.map_map]
  apply List.map_congr_left
  intro op _
  cases op <;> simp [query, resolveLast, lastX_eq]

theorem execute_current (p : Program) (style : Bool) :
    execute p.service style ((current p).map emit) = direct (reversed p) style := by
  rw [current_eq]
  exact execute_compile (reversed p) style

theorem values_iff (p : Program) :
    original p = current p ↔
      (.named ∈ view p.lines → resolve (.lookup p.scope) = (lastX p.scope).1) := by
  simp only [original, current, discover, List.map_map, List.map_inj_left]
  constructor
  · exact fun h hn => h .named hn
  · intro h op ho
    cases op with
    | named => exact h ho
    | _ => rfl

/-- In this particular change even exact block equality reflects
value equality. Lowering need not be injective on arbitrary IR. -/
theorem blocks_iff (p : Program) :
    (original p).map emit = (current p).map emit ↔ original p = current p := by
  refine ⟨?_, congrArg (List.map emit)⟩
  intro eq
  rw [values_iff]
  intro hn
  simp only [original, current, discover, List.map_map, List.map_inj_left] at eq
  have he := eq .named hn
  change emit (resolve (.lookup p.scope)) = emit (lastX p.scope).1 at he
  rw [lastX_eq] at he ⊢
  simp only [resolve] at he ⊢
  cases a : p.scope.lookup 'x' <;> cases b : p.scope.reverse.lookup 'x' <;>
    simp_all [emit, lower]

/-- Compare the two producers once per used scope. The returned count
charges binding inspections. The traversal of the source is separate. -/
def check (p : Program) : Bool × Nat :=
  if .named ∈ view p.lines then
    let a := search p.scope
    let b := lastX p.scope
    (decide (a.1 = b.1), a.2 + b.2)
  else (true, 0)

theorem check_iff (p : Program) : (check p).1 ↔ original p = current p := by
  rw [values_iff]
  unfold check
  split <;> simp_all [search_eq]

theorem check_cost (p : Program) :
    (check p).2 = if .named ∈ view p.lines then (search p.scope).2 + p.scope.length else 0 := by
  unfold check
  split <;> simp [lastX_eq]

private theorem same_failure (q : Query) :
    (emit (resolve q)).isNone = (emit (resolveLast q)).isNone := by
  cases q with
  | lookup xs =>
    have eq : xs.lookup 'x' = none ↔ xs.reverse.lookup 'x' = none := by
      simp [List.lookup_eq_none_iff]
    simp only [resolveLast, lastX_eq, resolve, emit]
    cases a : xs.lookup 'x' <;> cases b : xs.reverse.lookup 'x' <;> simp_all
  | _ => rfl

/-- Even complete ordered diagnostics cannot detect this change. -/
theorem same_diagnostics (p : Program) :
    diagnostics 0 p.lines ((original p).map emit) =
      diagnostics 0 p.lines ((current p).map emit) := by
  suffices ∀ (xs : List Line) (n : Nat),
      diagnostics n xs ((((view xs).map (query p)).map resolve).map emit) =
      diagnostics n xs ((((view xs).map (query p)).map resolveLast).map emit) from
    this p.lines 0
  intro xs
  induction xs with
  | nil => intro n; rfl
  | cons x xs ih =>
    intro n
    simp only [view, List.map_cons, diagnostics, same_failure]
    simp only [view] at ih
    rw [ih]

end StyleRepair.Publication.Evolution

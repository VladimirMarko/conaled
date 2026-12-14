import Applications.Sequences.CursorRotation
import Applications.Sequences.Occurrences

/-! Independent occurrence semantics. The reference queue marks the input
position once and moves that mark with the payload. The runtime needs only
the current ordinal, a deletion indicator or the end marker. -/
namespace Sequences.AbstractFIFO.Occurrence
variable {α : Type}

inductive Status where
  | live (i : Nat)
  | deleted
  | boundary
  deriving Repr, DecidableEq

def plain (xs : List α) := xs.map (fun x => (x,false))

structure Marked (α : Type) where
  entries : List (α × Bool)
  atEnd : Bool

/-- A live position selects the unique original token in this branch
of the computation. Equal values elsewhere carry no mark. -/
inductive Tracks : Option α → Status → Marked α → Prop where
  | selected (pre : List α) (x : α) (post : List α) :
    Tracks (some x) (.live pre.length) ⟨plain pre ++ (x,true) :: plain post,false⟩
  | lost (x : α) (xs : List α) : Tracks (some x) .deleted ⟨plain xs, false⟩
  | last (xs : List α) : Tracks none .boundary ⟨plain xs,true⟩

def pin : List α → Nat → List (α × Bool)
  | [], _ => []
  | x::xs, 0 => (x,true) :: plain xs
  | x::xs, i+1 => (x,false) :: pin xs i

def start (xs : List α) (i : Nat) : Marked α := ⟨pin xs i, decide (i = xs.length)⟩

def selectAt (xs : List α) (i : Nat) : Status :=
  if i = xs.length then .boundary else .live i

def Status.advance : Status → Status
  | .live i => .live (i+1)
  | s => s

theorem Tracks.prepend {t : Option α} {s : Status} {m : Marked α}
    (h : Tracks t s m) (y : α) : Tracks t s.advance ⟨(y,false)::m.entries,m.atEnd⟩ := by
  cases h with
  | selected pre x post => exact .selected (y::pre) x post
  | last xs => exact .last (y::xs)
  | lost x xs => exact .lost x (y::xs)

theorem initial (xs : List α) (i : Nat) (h : i ≤ xs.length) :
    Tracks xs[i]? (selectAt xs i) (start xs i) := by
  induction xs generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using h
    exact .last []
  | cons x xs ih =>
    cases i with
    | zero => exact .selected [] x xs
    | succ i =>
      have d := ih i (Nat.le_of_succ_le_succ h)
      simp only [List.getElem?_cons_succ, selectAt, List.length_cons, Nat.succ.injEq, start, pin]
      have a := d.prepend x
      simp only [selectAt, start] at a
      split <;> split at a <;> first | assumption | contradiction

def Marked.turn (m : Marked α) : Marked α :=
  ⟨Extension.rotate (lists _) m.entries, m.atEnd⟩

def Marked.push (m : Marked α) (x : α) : Marked α :=
  ⟨m.entries ++ [(x,false)], m.atEnd⟩

def Marked.drop (m : Marked α) : Marked α := ⟨m.entries.tail, m.atEnd⟩

def Status.drop : Status → Status
  | .live 0 => .deleted
  | .live (i+1) => .live i
  | s => s

def Status.turn (n : Nat) : Status → Status
  | .live 0 => .live (n-1)
  | .live (i+1) => .live i
  | s => s

theorem plain_snoc (xs : List α) (x : α) :
    plain (xs ++ [x]) = plain xs ++ [(x,false)] := List.map_append

variable {t : Option α} {s : Status} {m : Marked α}

theorem Tracks.push (h : Tracks t s m) (y : α) :
    Tracks t s (m.push y) := by
  cases h with
  | selected pre x post =>
    simpa only [Marked.push, plain_snoc, List.append_assoc, List.cons_append] using
      Tracks.selected pre x (post ++ [y])
  | lost x xs => simpa only [Marked.push, plain_snoc] using Tracks.lost x (xs ++ [y])
  | last xs => simpa only [Marked.push, plain_snoc] using Tracks.last (xs ++ [y])

theorem Tracks.drop (h : Tracks t s m) : Tracks t s.drop m.drop := by
  cases h with
  | selected pre x post =>
    cases pre with
    | nil => exact .lost x post
    | cons y pre => exact .selected pre x post
  | lost x xs => cases xs with
    | nil => exact .lost x []
    | cons _ ys => exact .lost x ys
  | last xs => cases xs with
    | nil => exact .last []
    | cons _ ys => exact .last ys

theorem Tracks.turn (h : Tracks t s m) : Tracks t (s.turn m.entries.length) m.turn := by
  cases h with
  | selected pre x post =>
    cases pre with
    | nil =>
      change Tracks _ (.live (plain post).length) ⟨plain post ++ [(x,true)], false⟩
      rw [show (plain post).length = post.length from by simp [plain]]
      exact .selected post x []
    | cons y pre =>
      change Tracks _ (.live pre.length)
        ⟨(plain pre ++ (x,true) :: plain post) ++ [(y,false)], false⟩
      rw [List.append_assoc]
      simpa only [plain_snoc, List.cons_append] using Tracks.selected pre x (post ++ [y])
  | lost x xs =>
    cases xs with
    | nil => exact .lost x []
    | cons y ys => exact (Tracks.lost x ys).push y
  | last xs =>
    cases xs with
    | nil => exact .last []
    | cons y ys => exact (Tracks.last ys).push y

def Marked.values (m : Marked α) := m.entries.map Prod.fst

theorem plain_values (xs : List α) : (plain xs).map Prod.fst = xs := by
  simp [plain, List.map_map, Function.comp_def]

theorem start_values (xs : List α) (i : Nat) : (start xs i).values = xs := by
  change (pin xs i).map Prod.fst = xs
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp only [pin, List.map_cons, plain_values, ih]

theorem Tracks.occurrence {i : Nat} (h : Tracks t (.live i) m) :
    ∃ pre x post, t = some x ∧ i = pre.length ∧
      m.entries = plain pre ++ (x,true) :: plain post ∧
      m.values[i]? = some x ∧ (x,pre ++ post) ∈ Occurrences.picks m.values := by
  cases h with
  | selected pre x post =>
    refine ⟨pre,x,post,rfl,rfl,rfl,?_⟩
    simp only [Marked.values, List.map_append, List.map_cons, plain_values]
    refine ⟨?_, (Occurrences.mem_picks_iff _ _ _).mpr ⟨pre,post,rfl,rfl⟩⟩
    simp

def scan : List (α × Bool) → Status
  | [] => .deleted
  | (_,true) :: _ => .live 0
  | (_,false) :: rest => (scan rest).advance

def Marked.status (m : Marked α) := if m.atEnd then Status.boundary else scan m.entries

theorem Tracks.correct (h : Tracks t s m) : m.status = s := by
  cases h with
  | last => rfl
  | lost x xs =>
    change scan (plain xs) = .deleted
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      change (scan (plain ys)).advance = _
      rw [ih]
      rfl
  | selected pre x post =>
    change scan (plain pre ++ (x,true)::plain post) = .live pre.length
    induction pre with
    | nil => rfl
    | cons y ys ih =>
      change (scan (plain ys ++ (x,true)::plain post)).advance = _
      rw [ih]
      rfl

theorem Marked.push_values (d : Marked α) (x : α) :
    (d.push x).values = d.values ++ [x] := by
  rw [push, values, List.map_append]; rfl

theorem Marked.drop_values (d : Marked α) : d.drop.values = d.values.tail := by
  rcases d with ⟨_ | _,_⟩ <;> rfl

theorem Marked.turn_values (d : Marked α) :
    d.turn.values = Extension.rotate (lists α) d.values := by
  rcases d with ⟨_ | ⟨⟨x,b⟩, xs⟩,a⟩
  · rfl
  · exact List.map_append

theorem Tracks.removed (h : Tracks t .deleted m) :
    ∃ x xs, t = some x ∧ m = ⟨plain xs, false⟩ := by
  cases h
  exact ⟨_, _, rfl, rfl⟩

theorem Tracks.end_marker (h : Tracks t .boundary m) :
    t = none ∧ ∃ xs, m = ⟨plain xs, true⟩ := by
  cases h
  exact ⟨rfl, _, rfl⟩

end Sequences.AbstractFIFO.Occurrence

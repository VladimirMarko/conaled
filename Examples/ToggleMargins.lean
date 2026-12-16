import Examples.OddTransitions

/-! Apply three ordered summaries without translating across the cuts. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Border
open Incremental.Ordered Examples.OddTransitions Examples.OrderedRecognition Letter
open Sequences.OrderedSummary Examples.TransitionCodes
variable {r : Nat} [NeZero r]

abbrev Piece (r : Nat) := Segment Letter (OddMask r)

structure Parts (r : Nat) where
  before : Piece r
  middle : Piece r
  after : Piece r

def Parts.read (p : Parts r) (s : Fin (r*2)) :=
  applyMask p.after.effect (applyMask p.middle.effect (applyMask p.before.effect s))

def Parts.edit (p : Parts r) (z : Nat × Letter) : Parts r :=
  let (i,a) := z
  if i < p.before.size then
    {p with before := (p.before.replace emit a i).tree}
  else
    let j := i-p.before.size
    if j < p.middle.size then
      {p with middle := (p.middle.replace emit a j).tree}
    else
      {p with after := (p.after.replace emit a (j-p.middle.size)).tree}

def Parts.Good (p : Parts r) (w : List Letter) :=
  ∃ l m h, w = l ++ (m ++ h) ∧ p.before.Represents emit l ∧
      p.middle.Represents emit m ∧ p.after.Represents emit h

theorem Parts.Good.edit {p : Parts r} {w : List Letter} (ok : p.Good w)
    (z : Nat × Letter) : (p.edit z).Good (w.set z.1 z.2) := by
  obtain ⟨l,m,h,rfl,L,M,H⟩ := ok
  rcases z with ⟨i,a⟩
  simp only [Parts.edit,L.size_eq,M.size_eq]
  split
  · rename_i k
    exact ⟨_,_,_, List.set_append_left i a k,(L.replace a i).1,M,H⟩
  · rename_i k
    rw [List.set_append_right i a (Nat.le_of_not_lt k)]
    split
    · rename_i j
      rw [List.set_append_left _ a j]
      exact ⟨_,_,_,rfl,L,(M.replace a _).1,H⟩
    · rename_i j
      rw [List.set_append_right _ a (Nat.le_of_not_lt j)]
      exact ⟨_,_,_,rfl,L,M,(H.replace a _).1⟩

theorem Parts.Good.read {p : Parts r} {w : List Letter} (ok : p.Good w)
    (s : Fin (r*2)) : p.read s = (transition (lamps r) w).get s := by
  obtain ⟨l,m,h,rfl,L,M,H⟩ := ok
  rw [Parts.read,L.effect_eq,M.effect_eq,H.effect_eq,← OddTransitions.sequence,← OddTransitions.sequence,
    ← summary_append,← summary_append]
  exact direct_transition _ emit applyMask read_empty OddTransitions.sequence step s _

def prepare (l m h : List Letter) : Parts r :=
  ⟨Segment.prepare emit l,Segment.prepare emit m,Segment.prepare emit h⟩

theorem ready (l m h : List Letter) : (prepare (r := r) l m h).Good (l ++ (m ++ h)) :=
  ⟨_,_,_,rfl,(Segment.prepare_spec _ _).1,(Segment.prepare_spec _ _).1,
    (Segment.prepare_spec _ _).1⟩

theorem Parts.Good.after_edits {p : Parts r} {w : List Letter} (ok : p.Good w)
    (es : List (Nat × Letter)) :
    (es.foldl Parts.edit p).Good (es.foldl (substitutions Letter).update w) := by
  induction es generalizing p w with
  | nil => exact ok
  | cons e es ih => exact ih (ok.edit e)

theorem core (p : Parts r) (i : Nat) (a : Letter)
    (outside : i < p.before.size ∨ p.before.size + p.middle.size ≤ i) :
    (p.edit (i,a)).middle = p.middle := by
  simp only [Parts.edit]
  split_ifs <;> first | rfl | omega

def partition (w : List Letter) : List Letter × List Letter × List Letter :=
  let k := w.idxOf advance
  let rest := w.drop k
  let j := rest.length - rest.reverse.idxOf advance
  (w.take k,rest.take j,rest.drop j)

theorem partition_eq (w : List Letter) :
    (partition w).1 ++ ((partition w).2.1 ++ (partition w).2.2) = w := by
  simp [partition]

def atMargins (p : Parts r) (s : Fin r × Fin 2) :=
  let z := run p.middle.effect (s.1-p.before.effect.move,s.2)
  (z.1-p.after.effect.move,z.2)

theorem vacant (p : Parts r) (s : Fin r × Fin 2) (left : p.before.effect.flips = [])
    (right : p.after.effect.flips = []) :
    p.read (finProdFinEquiv s) = finProdFinEquiv (atMargins p s) := by
  simp [Parts.read,atMargins,applyMask,run,left,right]

def start (w : List Letter) : Parts r :=
  let (l,m,h) := partition w
  prepare l m h

theorem initial (w : List Letter) : (start (r := r) w).Good w := by
  have h := ready (r := r) (partition w).1 (partition w).2.1 (partition w).2.2
  rw [partition_eq] at h
  exact h

private theorem before_first (w : List Letter) : advance ∉ w.take (w.idxOf advance) := by
  intro h
  have lt := ((w.take_prefix (w.idxOf advance)).mem_iff_idxOf_lt_length advance).mp h
  exact (List.length_take_le _ _).not_gt lt

private theorem clear {t : Piece r} {w : List Letter} (ok : t.Represents emit w)
    (h : advance ∉ w) : t.effect.flips = [] := by
  induction ok with
  | empty => rfl
  | leaf a =>
    cases a <;> first | rfl | simp at h
  | join _ _ ih ik =>
    simp only [List.mem_append,not_or] at h
    change (OddTransitions.join _ _).flips = []
    simp only [OddTransitions.join,ih h.1,ik h.2]
    simp [cancel,translate]

theorem first_read (w : List Letter) (s : Fin r × Fin 2) :
    (start w).read (finProdFinEquiv s) = finProdFinEquiv (atMargins (start w) s) := by
  apply vacant
  · exact clear (Segment.prepare_spec _ _).1 (before_first w)
  · apply clear (Segment.prepare_spec _ _).1
    have h := before_first (w.drop (w.idxOf advance)).reverse
    rw [List.take_reverse,List.mem_reverse] at h
    exact h

theorem from_start (w : List Letter) (s : Fin (r*2)) (es : List (Nat × Letter)) :
    (es.foldl Parts.edit (start w)).read s =
      (transition (lamps r) (es.foldl (substitutions Letter).update w)).get s :=
  ((initial w).after_edits es).read s

private theorem outside_edit :
    ((start (r := 4) [keep,advance,reset]).edit (0,advance)).middle =
      (start (r := 4) [keep,advance,reset]).middle :=
  core _ 0 advance (.inl (by decide +kernel))

private theorem both_sides (s : Fin 8) :
    (List.foldl Parts.edit (start (r := 4) [keep,advance,reset])
      [(0,advance),(2,keep)]).read s =
      (transition (lamps 4) [advance,advance,keep]).get s :=
  from_start (r := 4) [keep,advance,reset] s [(0,advance),(2,keep)]

private theorem at_start (s : Fin 4 × Fin 2) :
    (start (r := 4) [reset,advance,reset]).read (finProdFinEquiv s) =
      finProdFinEquiv (atMargins (start [reset,advance,reset]) s) :=
  first_read _ s

private theorem expose :
    let p := (prepare (r:=5) [keep] [advance] [reset]).edit (0,advance)
    p.read (finProdFinEquiv (0,0)) ≠ finProdFinEquiv (atMargins p (0,0)) := by
  decide +kernel

end Examples.Border

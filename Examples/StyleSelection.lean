import Applications.Incremental.Locate
import Applications.Incremental.Selection
import Examples.StyleCursor

namespace StyleRepair.Linked.Cursor
open Incremental.Cursor Incremental.Linked Incremental.Selection

def atByte (k : Nat) (xs : List (Nat × Problem)) :=
  xs.filter fun p => p.1 == k

private theorem atByte_append (k : Nat) (xs ys : List (Nat × Problem)) :
    atByte k (xs ++ ys) = atByte k xs ++ atByte k ys := List.filter_append ..

private theorem bounds {p : Nat × Problem} {b : Nat} {xs : List Entry}
    (h : p ∈ flat layout b xs) : b ≤ p.1 ∧ p.1 < b + extent layout xs := by
  induction xs generalizing b with
  | nil => simp [flat] at h
  | cons x xs ih =>
    have pos : 0 < layout.width x := Nat.zero_lt_succ _
    rw [flat, List.mem_append] at h
    rw [extent]
    rcases h with hp | hp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      dsimp
      omega
    · have := ih hp
      omega

private theorem outside {k b : Nat} {xs : List Entry}
    (lt : k < b ∨ b + extent layout xs ≤ k) :
    atByte k (flat layout b xs) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  have := bounds hp
  simp
  omega

private theorem row_events {i b : Nat} {xs : List Entry} (hi : i < xs.length) :
    let k := b + extent layout (xs.take i)
    atByte k (flat layout b xs) = (layout.events xs[i]).map (k, ·) := by
  intro k
  have split := List.take_append_drop i xs
  rw [List.drop_eq_getElem_cons hi] at split
  have pos : 0 < layout.width xs[i] := Nat.zero_lt_succ _
  have h := congrArg (flat layout b) split
  rw [← h, flat_append, flat]
  rw [atByte_append, atByte_append, outside (xs := xs.take i) (b := b) (.inr (le_refl k)),
    outside (xs := xs.drop (i+1)) (.inl (show b + extent layout (xs.take i) <
      b + extent layout (xs.take i) + layout.width xs[i] by omega))]
  unfold atByte
  simp [List.filter_map, Function.comp_def, k]

structure Focus where
  byte : Nat
  row : Entry
  issues : List (Nat × Problem)
  deriving DecidableEq, Repr

def inspectRow (s : Editor) (a : Address) : Tree.Search Entry :=
  let b := if a.1 = .left then 2 else 2 + s.file.left.index.val.info.width + 2
  (s.file.get a.1).index.val.locate b a.2

theorem inspect_bound (s : Editor) (a : Address) :
    (inspectRow s a).visits ≤ (s.file.get a.1).index.val.height := by
  unfold inspectRow
  rw [Tree.locate_visits]
  exact Tree.path_le ..

def focus (s : Editor) (p : Mark) : Option Focus := do
  let a ← p
  let (k, x) ← (inspectRow s a).answer
  return ⟨k, x, (layout.events x).map (k, ·)⟩

def fromReport (s : Session Binding Entry) (issues : List (Nat × Problem))
    (p : Mark) : Option Focus := do
  let (t,i) ← p
  let xs := (s.page.get t).items
  let x ← xs[i]?
  let b := if t = .left then 2 else 2 + extent layout s.page.left.items + 2
  let k := b + extent layout (xs.take i)
  return ⟨k, x, atByte k issues⟩

private theorem prefix_le (xs : List Entry) (i : Nat) :
    extent layout (xs.take i) ≤ extent layout xs := by
  have h := extent_append layout (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  omega

theorem focus_eq (s : Editor) (p : Mark) :
    focus s p = fromReport s.session (observe s.session).issues p := by
  rw [issues]
  rcases p with _ | ⟨t,i⟩
  · rfl
  have loc := (s.file.get t).index.property.locate_eq
  simp only [focus, inspectRow, fromReport, bind, Option.bind_some, loc, State.session,
    get_page, Part.region, Index.rows, s.file.left.index.property.correct.width]
  by_cases hi : i < (s.file.get t).index.val.items.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.bind_some, File.page, Part.region, Index.rows, atByte_append]
    cases t with
    | left =>
      have le := prefix_le s.file.left.index.val.items i
      have lt : 2 + extent layout (s.file.left.index.val.items.take i) <
          2 + extent layout s.file.left.index.val.items + 2 := by omega
      simp only [File.get, ↓reduceIte] at hi ⊢
      rw [outside (xs := s.file.right.index.val.items) (.inl lt), row_events hi, List.append_nil]
    | right =>
      simp only [File.get, reduceCtorEq, ↓reduceIte] at hi ⊢
      have le : 2 + extent layout s.file.left.index.val.items ≤
          2 + extent layout s.file.left.index.val.items + 2 +
            extent layout (s.file.right.index.val.items.take i) := by omega
      rw [outside (xs := s.file.left.index.val.items) (.inr le), row_events hi, List.nil_append]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl

def watch (d : Document) (a : Address) (qs : List Patch) : Editor × Mark :=
  let s := openFile d
  qs.foldl (follow cache) (s, select s a)

def labelled (d : Document) (qs : List Patch) :=
  qs.foldl (reference comment) (d, label d.page)

theorem watch_matches (d : Document) (a : Address) (qs : List Patch) :
    Matches cache a (watch d a qs) (labelled d qs) :=
  (start (m := layout) cache d a).history cache_laws qs

def answerAt (d : Document) (a : Address) (qs : List Patch) :=
  let (s, p) := watch d a qs
  (s.revision, s.reply, p, focus s p)

/-- A fresh compile, a scan for the original identifier and a filter
of the complete ordered diagnostics give the same answer at every prefix. -/
theorem answerAt_eq (d : Document) (a : Address) (qs : List Patch) :
    let (z, l) := labelled d qs
    let p := scan l (.original a)
    answerAt d a qs =
      (z.revision, z.reply, p, fromReport (store cache z) (rebuild z).issues p) := by
  have h := watch_matches d a qs
  dsimp only [answerAt]
  rw [h.tracks.scan, focus_eq, h.source, observe_store]
  exact congrArg (fun s => (s.revision, s.reply, (watch d a qs).2,
    fromReport (store cache (labelled d qs).1) (rebuild (labelled d qs).1).issues
      (watch d a qs).2)) h.source

theorem focus_live (d : Document) (a : Address) (qs : List Patch) :
    let (s, p) := watch d a qs
    (focus s p).isSome = p.isSome := by
  have h := watch_matches d a qs
  dsimp only
  rw [focus_eq, h.source]
  cases hp : (watch d a qs).2 with
  | none => rfl
  | some b =>
    rcases b with ⟨t,i⟩
    have hl := (List.getElem?_eq_some_iff.mp ((h.tracks t i).mpr hp)).choose
    rw [h.aligned t] at hl
    have hi : i < ((store cache (labelled d qs).1).page.get t).items.length := by
      cases t <;> simpa [store, Page.map, Page.get, Region.map] using hl
    simp only [fromReport, bind, Option.bind_some, List.getElem?_eq_getElem hi]
    rfl

theorem focus_repack (s : Editor) (p : Mark) : focus s.repack p = focus s p := by
  rw [focus_eq, focus_eq, State.session_repack]

end StyleRepair.Linked.Cursor

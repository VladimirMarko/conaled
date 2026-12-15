import Applications.Incremental.Splice
import Examples.StyleBytes

namespace StyleRepair.TextEdit
open Incremental.Splice Linked Linked.Cursor

structure Patch where
  revision : Nat
  edit : Edit UInt8
  deriving Repr, DecidableEq

inductive Status where
  | accepted | stale | malformed
  deriving Repr, DecidableEq

structure Editor where
  revision : Nat
  source : Source
  selected : Option Nat
  status : Status
  deriving Repr, DecidableEq

structure Raw where
  revision : Nat
  data : Bytes
  marks : List Bool
  status : Status
  deriving Repr, DecidableEq

/-- Both cuts must be character boundaries, even for a byte-for-byte
replacement. The entire result must also parse. -/
def cuts (bs : Bytes) (e : Edit UInt8) : Bool :=
  decide (e.start + e.count ≤ bs.length) &&
    (decode (bs.take e.start)).isSome && (decode (bs.drop (e.start + e.count))).isSome &&
    (decode e.insert).isSome

def splice (bs : Bytes) (e : Edit UInt8) : Bytes :=
  let a := bs.toArray
  (a.extract 0 e.start ++ e.insert.toArray ++ a.extract (e.start + e.count) a.size).toList

theorem splice_eq (bs : Bytes) (e : Edit UInt8) : splice bs e = e.replace bs := by
  simp [splice, Edit.replace, List.extract_eq_take_drop,
    List.append_assoc]

def start (d : Source) (k : Nat) : Editor :=
  ⟨0, d, (some k).filter d.allowed, .accepted⟩

def tag (bs : Bytes) (d : Source) (k : Nat) : Raw :=
  ⟨0, bs, prune d.allowed (pin bs.length k), .accepted⟩

def applyPatch (s : Editor) (p : Patch) : Editor :=
  if s.revision ≠ p.revision then { s with status := .stale }
  else
    let bs := s.source.encode
    if cuts bs p.edit then
      match recognize (splice bs p.edit) with
      | none => { s with status := .malformed }
      | some d =>
        ⟨s.revision + 1, d, (p.edit.move s.selected).filter d.allowed, .accepted⟩
    else { s with status := .malformed }

def applyRaw (r : Raw) (p : Patch) : Raw :=
  if r.revision ≠ p.revision then { r with status := .stale }
  else if cuts r.data p.edit then
    let bs := p.edit.replace r.data
    match recognize bs with
    | none => { r with status := .malformed }
    | some d =>
      ⟨r.revision + 1, bs, prune d.allowed (p.edit.markers.replace r.marks), .accepted⟩
  else { r with status := .malformed }

structure Matches (s : Editor) (r : Raw) : Prop where
  revision : s.revision = r.revision
  status : s.status = r.status
  parsed : recognize r.data = some s.source
  shape : r.marks.length = r.data.length
  tracks : Tracks r.marks s.selected
  live : ∀ k, s.selected = some k → s.source.allowed k

variable {bs : Bytes} {d : Source} {s : Editor} {r : Raw}

theorem initial (h : recognize bs = some d) (k : Nat) :
    Matches (start d k) (tag bs d k) := by
  refine ⟨rfl,rfl,h,by simp [tag, prune, pin],?_,?_⟩
  · have rel := (pin_tracks bs.length k).prune d.allowed
    by_cases hk : k < bs.length
    · simpa [hk, start, tag] using rel
    · have no : d.allowed k = false := by
        cases he : d.allowed k with
        | false => rfl
        | true => exact False.elim (hk (by rw [← encode_recognize h]; exact Source.in_bounds he))
      simpa [start, tag, hk, no, Option.filter] using rel
  · intro i eq
    dsimp [start] at eq
    exact (Option.filter_eq_some_iff.mp eq).2

theorem Matches.next (h : Matches s r) (p : Patch) :
    Matches (applyPatch s p) (applyRaw r p) := by
  simp only [applyPatch, applyRaw, h.revision, encode_recognize h.parsed, splice_eq]
  split
  · exact ⟨rfl,rfl,h.parsed,h.shape,h.tracks,h.live⟩
  split
  · rename_i ok
    cases hp : recognize (p.edit.replace r.data) with
    | none => exact ⟨rfl,rfl,h.parsed,h.shape,h.tracks,h.live⟩
    | some x =>
      have le : p.edit.start ≤ r.marks.length := by
        simp only [cuts, Bool.and_eq_true, decide_eq_true_eq] at ok
        rw [h.shape]
        exact (Nat.le_add_right ..).trans ok.1.1.1
      refine ⟨rfl,rfl,hp,?_,(h.tracks.move _ le).prune x.allowed,?_⟩
      · simpa [prune] using p.edit.length_markers h.shape
      · intro k hk
        exact (Option.filter_eq_some_iff.mp hk).2
  · exact ⟨rfl,rfl,h.parsed,h.shape,h.tracks,h.live⟩

theorem Matches.history (h : Matches s r) (ps : List Patch) :
    Matches (ps.foldl applyPatch s) (ps.foldl applyRaw r) := by
  induction ps generalizing s r with
  | nil => exact h
  | cons p _ ih => exact ih (h.next p)

def answer (s : Editor) := s.selected.bind (readAt s.source)

def reference (r : Raw) : Option Focus := do
  let x ← recognize r.data
  let k ← r.marks.idxOf? true
  let i ← ordinal k 2 x.rows
  let l ← x.rows[i]?
  return ⟨k, build x.scope l, atByte k (rebuild x.doc).issues⟩

theorem Matches.answer_eq (h : Matches s r) : answer s = reference r := by
  simp only [answer, reference, bind, h.parsed, Option.bind_some, h.tracks.scan]
  cases s.selected with
  | none => rfl
  | some k =>
    rw [Option.bind_some, readAt_eq]
    simp [Option.map_eq_bind]

theorem Matches.available (h : Matches s r) : (answer s).isSome = s.selected.isSome := by
  unfold answer
  cases eq : s.selected with
  | none => rfl
  | some k => exact (readAt_live _ _).trans (h.live k eq)

theorem lost (s : Editor) (h : s.selected = none) (ps : List Patch) :
    (ps.foldl applyPatch s).selected = none := by
  induction ps generalizing s with
  | nil => exact h
  | cons p _ ih =>
    apply ih
    dsimp only [applyPatch]
    split_ifs <;> first | exact h | split <;> simp [h, Edit.move]

private theorem accepted {p : Patch} (h : (applyPatch s p).status = .accepted) :
    let t := applyPatch s p
    p.edit.start ≤ s.source.encode.length ∧
    t.source.encode = p.edit.replace s.source.encode ∧
    t.selected = (p.edit.move s.selected).filter t.source.allowed := by
  simp only [applyPatch, splice_eq] at h ⊢
  split at h <;> try contradiction
  rename_i eq
  rw [ite_eq_right eq]
  split at h <;> try contradiction
  rename_i valid
  rw [ite_eq_left valid]
  cases hp : recognize (p.edit.replace s.source.encode) <;> simp only [hp] at h ⊢
  · contradiction
  simp only [cuts, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨(Nat.le_add_right ..).trans valid.1.1.1, encode_recognize hp, trivial⟩

/-- Offer an old mark exactly on an untouched prefix or translated
suffix byte which remains an opcode in the new parse. -/
theorem selected_iff {p : Patch} {i : Nat} (old : s.selected = some i)
    (ok : (applyPatch s p).status = .accepted) (j : Nat) :
    (applyPatch s p).selected = some j ↔
      ((i < p.edit.start ∧ j = i) ∨
        (p.edit.start + p.edit.count ≤ i ∧ j + p.edit.count = i + p.edit.insert.length)) ∧
      (applyPatch s p).source.allowed j := by
  rw [(accepted ok).2.2, old, Option.filter_eq_some_iff]
  apply and_congr_left
  intro _
  simp only [Edit.move, Option.bind_some]
  split_ifs <;> simp <;> omega

theorem survives {p : Patch} {i j : Nat}
    (old : s.selected = some i) (ok : (applyPatch s p).status = .accepted)
    (live : (applyPatch s p).selected = some j) :
    (j < p.edit.start ∨ p.edit.start + p.edit.insert.length ≤ j) ∧
    (applyPatch s p).source.encode[j]? = s.source.encode[i]? := by
  obtain ⟨le, text, mark⟩ := accepted ok
  rw [text]
  rw [mark, old] at live
  exact p.edit.survives le (Option.filter_eq_some_iff.mp live).1

theorem original_byte {i j : Nat} (old : s.selected = some i) (ps : List Patch)
    (live : (ps.foldl applyPatch s).selected = some j) :
    (ps.foldl applyPatch s).source.encode[j]? = s.source.encode[i]? := by
  induction ps generalizing s i with
  | nil => simp only [List.foldl_nil, old, Option.some.injEq] at live; subst j; rfl
  | cons p ps ih =>
    cases hp : (applyPatch s p).selected with
    | none => exact absurd ((lost _ hp ps).symm.trans live) (by simp)
    | some k =>
      refine (ih hp live).trans ?_
      by_cases ok : (applyPatch s p).status = .accepted
      · exact (survives old ok hp).2
      · have same : (applyPatch s p).source = s.source ∧
            (applyPatch s p).selected = s.selected := by
          dsimp only [applyPatch] at ok ⊢
          split_ifs <;> first | exact ⟨rfl,rfl⟩ | split <;> simp_all
        rw [same.1]
        rw [same.2,old,Option.some.injEq] at hp
        rw [hp]

end StyleRepair.TextEdit

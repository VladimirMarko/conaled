import Examples.StyleSelection

/-! A single scoped region, encoded in UTF-8. Every record, including
the initial header, ends with LF. The second editor region stays empty. -/
namespace StyleRepair.TextEdit
open Linked Linked.Cursor Incremental.Linked Incremental.Cursor

abbrev Bytes := List UInt8
def bytes (s : String) : Bytes := s.toByteArray.data.toList
def decode (bs : Bytes) := String.fromUTF8? ⟨bs.toArray⟩

structure Source where
  scope : Binding
  rows : List Line
  deriving Repr, DecidableEq

def Source.doc (d : Source) : Document :=
  ⟨0, ⟨⟨d.scope, d.rows⟩, ⟨none, []⟩⟩, .accepted⟩

def encodeRows : List Line → Bytes
  | [] => []
  | l :: ls => bytes l.text ++ 10 :: encodeRows ls

def Source.encode (d : Source) : Bytes := bytes (header d.scope) ++ 10 :: encodeRows d.rows

def parseHeader : Bytes → Option Binding
  | [45] => some none
  | [48] => some (some false)
  | [49] => some (some true)
  | _ => none

def parseRows (bs : Bytes) : Option Source := do
  let h :: rows := bs.splitOn 10 | none
  let scope ← parseHeader h
  let lines ← rows.dropLast.mapM fun row => (decode row).bind parse
  return ⟨scope, lines⟩

/-- Require the decoded records to cover the exact original bytes.
This rejects an unterminated last record, including a lone header. -/
def recognize (bs : Bytes) := (parseRows bs).filter fun d => d.encode == bs

theorem encode_recognize {bs : Bytes} {d : Source} (h : recognize bs = some d) :
    d.encode = bs :=
  eq_of_beq (Option.filter_eq_some_iff.mp h).2

def ordinal (k : Nat) (base : Nat) : List Line → Option Nat
  | [] => none
  | x :: xs =>
    if base = k then some 0
    else (ordinal k (base + x.text.utf8ByteSize + 1) xs).map Nat.succ

/-- Instrument the linear search independently of the subsequent tree descent. -/
def probe (k base : Nat) : List Line → Option Nat × Nat
  | [] => (none, 0)
  | x :: xs =>
    if base = k then (some 0, 1)
    else
      let tail := probe k (base + x.text.utf8ByteSize + 1) xs
      (tail.1.map Nat.succ, tail.2 + 1)

theorem probe_eq (k base : Nat) (xs : List Line) :
    probe k base xs =
      (ordinal k base xs, ((ordinal k base xs).map Nat.succ).getD xs.length) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    simp only [probe, ordinal, ih]
    split
    · rfl
    · cases ordinal k (base + x.text.utf8ByteSize + 1) xs <;> rfl

def Source.allowed (d : Source) (k : Nat) := (ordinal k 2 d.rows).isSome

theorem ordinal_eq {xs : List Line} {k b i : Nat} (e : Binding)
    (h : ordinal k b xs = some i) :
    i < xs.length ∧ b + extent layout ((xs.map (build e)).take i) = k ∧
      k < b + (encodeRows xs).length := by
  induction xs generalizing i b with
  | nil => contradiction
  | cons x xs ih =>
    simp only [ordinal] at h
    split at h
    · rename_i eq
      cases h
      simp [extent, encodeRows, eq]
      omega
    · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨lt,offset,bound⟩ := ih hj
      simp only [List.length_cons, List.map_cons, List.take_succ_cons, extent,
        encodeRows, List.length_append, bytes, Array.length_toList]
      change j.succ < xs.length + 1 ∧
        b + (x.text.utf8ByteSize + 1 + extent layout ((xs.map (build e)).take j)) = k ∧
        k < b + (x.text.utf8ByteSize + ((encodeRows xs).length + 1))
      omega

theorem ordinal_start (e : Binding) (xs : List Line) (b i : Nat) (hi : i < xs.length) :
    ordinal (b + extent layout ((xs.map (build e)).take i)) b xs = some i := by
  induction xs generalizing b i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => simp [ordinal, extent]
    | succ i =>
      have lt : i < xs.length := Nat.lt_of_succ_lt_succ hi
      let n := extent layout ((xs.map (build e)).take i)
      have eq : b + (layout.width (build e x) + n) = b + x.text.utf8ByteSize + 1 + n := by
        change b + (x.text.utf8ByteSize + 1 + n) = _
        omega
      unfold n at eq
      simp only [List.map_cons, List.take_succ_cons, extent, ordinal, eq]
      rw [ite_eq_right (by omega), ih _ _ lt]
      rfl

theorem Source.in_bounds {d : Source} {k : Nat} (ok : d.allowed k) :
    k < d.encode.length := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp ok
  have bound := (ordinal_eq d.scope hi).2.2
  have len : (bytes (header d.scope)).length = 1 := by
    match d.scope with
    | none | some false | some true => rfl
  simp only [Source.encode, List.length_append, len, List.length_cons]
  omega

def readAt (d : Source) (k : Nat) :=
  Linked.Cursor.focus (openFile d.doc) ((ordinal k 2 d.rows).map (Side.left, ·))

/-- Compare the tree lookup with fresh compilation and the complete
list of diagnostics at the requested byte. -/
theorem readAt_eq (d : Source) (k : Nat) :
    readAt d k = (ordinal k 2 d.rows).bind fun i =>
      d.rows[i]?.map fun l => Focus.mk k (build d.scope l) (atByte k (rebuild d.doc).issues) := by
  rw [readAt, focus_eq, openFile, session_load, observe_store]
  cases h : ordinal k 2 d.rows with
  | none => rfl
  | some i =>
    obtain ⟨hi,e,_⟩ := ordinal_eq d.scope h
    simp only [Option.map_some, Option.bind_some, fromReport, bind, store, Source.doc,
      Page.map, Page.get, Region.map, cache, List.getElem?_map, List.getElem?_eq_getElem hi,
      ↓reduceIte, e]
    rfl

theorem readAt_live (d : Source) (k : Nat) : (readAt d k).isSome = d.allowed k := by
  rw [readAt_eq, Source.allowed]
  cases h : ordinal k 2 d.rows with
  | none => rfl
  | some i => simp [(ordinal_eq d.scope h).1]

end StyleRepair.TextEdit

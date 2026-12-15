import Examples.StyleNames

/-! Reuse the byte editor for recognition and selection. Compare rows at
both ends to recover a replacement, then shift the surviving postings. -/
namespace StyleRepair.TextEdit.Names
open Incremental.Postings

structure Strip where
  prefixRows : List Line
  old : List Line
  fresh : List Line

def strip : List Line → List Line → Strip
  | x :: xs, y :: ys =>
    if x = y then
      let z := strip xs ys
      {z with prefixRows := x :: z.prefixRows}
    else ⟨[],x :: xs,y :: ys⟩
  | xs, ys => ⟨[],xs,ys⟩

theorem strip_eq (xs ys : List Line) :
    let z := strip xs ys
    xs = z.prefixRows ++ z.old ∧ ys = z.prefixRows ++ z.fresh := by
  induction xs generalizing ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      by_cases e : x = y
      · subst y
        simpa [strip] using ih ys
      · simp [strip,e]

def update (t : Table Key) (xs ys : List Line) :=
  let a := strip xs ys
  let b := strip a.old.reverse a.fresh.reverse
  let lo := 2 + format.size a.prefixRows
  Incremental.Postings.repair format t lo (lo + format.size b.old.reverse) b.fresh.reverse

theorem exact_update {t : Table Key} {xs : List Line} (h : Exact format 2 xs t)
    (ys : List Line) : Exact format 2 ys (update t xs ys) := by
  have a := strip_eq xs ys
  unfold update
  generalize strip xs ys = p at a ⊢
  dsimp only
  have b := strip_eq p.old.reverse p.fresh.reverse
  generalize strip p.old.reverse p.fresh.reverse = q at b ⊢
  have old := congrArg List.reverse b.1
  have fresh := congrArg List.reverse b.2
  simp only [List.reverse_reverse,List.reverse_append] at old fresh
  rw [a.1,old] at h
  rw [a.2,fresh]
  exact h.repair _

inductive Action where
  | bind (c : Char) (v : Option Bool)
  | edit (p : Patch)

structure State where
  env : Scope
  doc : Editor
  table : Table Key

structure Reference where
  env : Scope
  raw : Raw

def start (env : Scope) (d : Source) (k : Nat) : State :=
  ⟨env,TextEdit.start d k,build format 2 d.rows⟩

def step (s : State) : Action → State
  | .bind c v => { s with env := change s.env c v }
  | .edit p =>
    let d := applyPatch s.doc p
    if d.status = .accepted then
      ⟨s.env,d,update s.table s.doc.source.rows d.source.rows⟩
    else {s with doc := d}

def spec (r : Reference) : Action → Reference
  | .bind c v => ⟨change r.env c v,r.raw⟩
  | .edit p => ⟨r.env,applyRaw r.raw p⟩

structure Valid (s : State) (r : Reference) : Prop where
  same : s.env = r.env
  matches_raw : Matches s.doc r.raw
  exact_rows : Exact format 2 s.doc.source.rows s.table

variable {s : State} {r : Reference}

theorem Valid.next (h : Valid s r) (a : Action) : Valid (step s a) (spec r a) := by
  cases a with
  | bind c v => exact ⟨congrArg (change · c v) h.same,h.matches_raw,h.exact_rows⟩
  | edit p =>
    simp only [step,spec]
    split
    · exact ⟨h.same,h.matches_raw.next _,exact_update h.exact_rows _⟩
    · rename_i rejected
      have eq : (applyPatch s.doc p).source = s.doc.source := by
        by_cases e : s.doc.revision ≠ p.revision
        · simp [applyPatch,e]
        by_cases g : cuts s.doc.source.encode p.edit
        · cases z : recognize (splice s.doc.source.encode p.edit) <;>
            simp [applyPatch,e,g,z] at rejected ⊢
        · simp [applyPatch,e,g]
      refine ⟨h.same,h.matches_raw.next _,?_⟩
      simp only [eq]
      exact h.exact_rows

theorem Valid.history (h : Valid s r) (as : List Action) :
    Valid (as.foldl step s) (as.foldl spec r) := by
  induction as generalizing s r with
  | nil => exact h
  | cons a as ih => exact ih (h.next a)

def next (s : State) (k : Nat) := answer s.table s.env s.doc.source.scope k

def guarded (s : State) (k : Nat) :=
  let h := s.doc.source.scope
  if possible k (enabled s.env h) (summary s.table)
  then render (scan k (enabled s.env h) format 2 s.doc.source.rows)
  else none

theorem Valid.guarded_eq (h : Valid s r) (k : Nat) : guarded s k = Names.next s k := by
  have eq := h.exact_rows.possible_eq k (enabled s.env s.doc.source.scope)
  simp only [guarded,Names.next,answer,h.exact_rows.query_eq]
  split at eq
  · rename_i hit
    rw [ite_eq_left hit]
  · rename_i miss
    rw [ite_eq_right miss,← eq]
    rfl

def fresh (r : Reference) (k : Nat) :=
  (recognize r.raw.data).bind fun d => Incremental.Cursor.first k (report r.env d.scope 2 d.rows)

theorem correct {bs : Bytes} {d : Source} (ok : recognize bs = some d) (env : Scope)
    (focus : Nat) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env d focus)
    let r := as.foldl spec ⟨env,tag bs d focus⟩
    Matches s.doc r.raw ∧ next s k = fresh r k := by
  have v : Valid (start env d focus) ⟨env,tag bs d focus⟩ :=
    ⟨rfl,initial ok _,exact_build format 2 d.rows⟩
  have h := v.history as
  refine ⟨h.matches_raw,?_⟩
  simp only [next,fresh,h.matches_raw.parsed,Option.bind_some,answer_eq h.exact_rows,h.same]

end StyleRepair.TextEdit.Names

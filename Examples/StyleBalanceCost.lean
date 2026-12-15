import Examples.StyleBalance

namespace StyleRepair.TextEdit.Window.Balance
open Incremental.Cursor Incremental.Splice

theorem cut_cost (f : File) (k : Nat) :
    let a := splitAtByte f k
    let h := f.body.val.height
    a.left.val.height ≤ h ∧ a.right.val.height ≤ h ∧
      a.visits ≤ h ∧ a.copies ≤ h - 1 := by
  have pos : 1 ≤ f.body.val.height := by cases f.body.val <;> simp [Tree.height]
  unfold splitAtByte
  dsimp only
  split
  · exact ⟨pos, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
  split
  · rename_i lt
    let p := f.body.divide (k-2) lt
    obtain ⟨l,r,c,v⟩ := Tree.partition_cost _ _ _ p.property.2
    exact ⟨l,r,v,show p.val.copies ≤ f.body.val.height - 1 by omega⟩
  · exact ⟨le_rfl, pos, Nat.zero_le _, Nat.zero_le _⟩

private theorem joined (f : File) (i j : Nat) (d : Source) :
    let g := assemble (splitAtByte f i) (splitAtByte f j) d
    g.body.val.height ≤ max f.body.val.height (Index.limit g.body.val.info.count) + 2 := by
  intro g
  have len : d.rows.length ≤ g.body.val.info.count := by
    rw [g.body.property.correct.count]
    change _ ≤ g.body.rows.length
    simp [g, assemble]
    omega
  have bound : Index.limit d.rows.length ≤ Index.limit g.body.val.info.count :=
    Nat.add_le_add_left (Nat.clog_mono_right _ len) _
  let a := splitAtByte f i
  let b := splitAtByte f j
  let t : Rows := .build d.rows
  have u := Index.height_append a.left t
  have v := Index.height_append (a.left.append t) b.right
  have l : a.left.val.height ≤ f.body.val.height := (cut_cost f i).1
  have r : b.right.val.height ≤ f.body.val.height := (cut_cost f j).2.1
  have m : t.val.height ≤ Index.limit d.rows.length := Index.height_build _
  change ((a.left.append t).append b.right).val.height ≤ _
  omega

theorem parsed_height {f g : File} {e : Edit UInt8} (h : reparse f e = some g) :
    g.body.val.height ≤ max f.body.val.height (Index.limit g.body.val.info.count) + 2 := by
  unfold reparse localParse at h
  split_ifs at h
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact joined ..

/-- The role check of the periodic policy uses this intermediate height
before any scheduled or early rebuild. -/
theorem transient (s : Buffer) (p : Patch) :
    let t := update s p
    (t.file = s.file ∧ t.revision = s.revision) ∨
      (t.status = .accepted ∧ t.revision = s.revision + 1 ∧
        height t ≤ max (height s) (Index.limit (count t)) + 2) := by
  unfold update updateWith
  split
  · exact .inl ⟨rfl,rfl⟩
  cases h : reparse s.file p.edit with
  | none => exact .inl ⟨rfl,rfl⟩
  | some g => exact .inr ⟨rfl,rfl,parsed_height h⟩

def Bounded (period : Nat) (s : Buffer) : Prop :=
  height s ≤ Index.limit (count s) + 3 * (s.revision % period)

private theorem clock {n p : Nat} (pos : 0 < p) (h : (n+1) % p ≠ 0) :
    (n+1) % p = n % p + 1 := by
  rw [← Nat.mod_add_mod] at h ⊢
  have lt := Nat.mod_lt n pos
  have neq : n % p + 1 ≠ p := by
    intro eq
    rw [eq, Nat.mod_self] at h
    contradiction
  exact Nat.mod_eq_of_lt (by omega)

theorem Bounded.next {period : Nat} (pos : 0 < period) {s : Buffer} (ok : Bounded period s)
    (p : Patch) : Bounded period (periodic period s p) := by
  let t := update s p
  unfold periodic
  dsimp only
  split
  · unfold Bounded height count
    simp only [reshape, Index.reshape_eq]
    have eq (ls : List Line) : (Index.build (m := measure) ls).val.info.count = ls.length := by
      rw [(Index.build (m := measure) ls).property.correct.count]
      exact congrArg List.length (Index.rows_build _)
    rw [eq]
    exact (Index.height_build _).trans (Nat.le_add_right ..)
  · rename_i no
    change Bounded period t
    rcases transient s p with ⟨file, rev⟩ | ⟨acc, rev, ht⟩
    · unfold Bounded height count
      unfold t
      rw [file, rev]
      exact ok
    · simp only [due, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
        acc, true_and, not_or, not_lt] at no
      have le := Index.limit_step no.2
      have tick := clock pos (rev ▸ no.1 : (s.revision + 1) % period ≠ 0)
      unfold Bounded at ok ⊢
      unfold t
      rw [rev, tick]
      omega

theorem bounded {period : Nat} (pos : 0 < period) (d : Source) (k : Nat) (ps : List Patch) :
    Bounded period (ps.foldl (periodic period) (loadSource d k)) := by
  have init : Bounded period (loadSource d k) := by
    let t : Rows := .build d.rows
    have cnt : t.val.info.count = d.rows.length :=
      t.property.correct.count.trans (congrArg List.length (Index.rows_build d.rows))
    change t.val.height ≤ Index.limit t.val.info.count + _
    rw [cnt]
    exact (Index.height_build _).trans (Nat.le_add_right ..)
  generalize loadSource d k = s at *
  induction ps generalizing s with
  | nil => exact init
  | cons p ps ih => exact ih _ (init.next pos p)

/-- Two splits and one read priced on the current tree. A stale or
out-of-bounds request need not perform either split. -/
theorem paths {period : Nat} (pos : 0 < period) (d : Source) (k : Nat) (ps : List Patch)
    (i j cursor : Nat) :
    let s := ps.foldl (periodic period) (loadSource d k)
    let cap := Index.limit (count s) + 3 * (period - 1)
    let a := splitAtByte s.file i
    let b := splitAtByte s.file j
    (search s.file cursor).2 ≤ cap ∧ a.visits + b.visits ≤ 2 * cap ∧
      a.copies + b.copies ≤ 2 * (cap - 1) := by
  intro s cap a b
  have bd : Bounded period s := bounded pos d k ps
  have hh : s.file.body.val.height ≤ cap := by
    change height s ≤ _
    unfold Bounded at bd
    unfold cap
    have := Nat.mod_lt s.revision pos
    omega
  have ha := cut_cost s.file i
  have hb := cut_cost s.file j
  refine ⟨(search_eq _ _).2.trans hh, ?_⟩
  unfold a b
  omega

theorem bulk_bound (d : Source) (k : Nat) (ps : List Patch) :
    let t := ps.foldl (updateWith bulk) (loadSource d k)
    height t ≤ Index.limit (count t) := by
  rw [bulk_history]
  simpa only [Bounded, Nat.mod_one, Nat.mul_zero, Nat.add_zero] using
    bounded (period := 1) (by decide) d k ps

end StyleRepair.TextEdit.Window.Balance

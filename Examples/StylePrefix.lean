import Examples.StyleSwitch

/-! Reuse a check of an immutable prefix of the old capture journal. -/
namespace StyleRepair.Publication.Handoff
open Durability Durability.Publication Evolution Evidence Switch

/-- Work computed against a particular ordered snapshot. The equality
is a specification for trusted preparation, not an input decoder. -/
structure Prepared where
  base : Exact.Journal
  flags : Flags
  checked : flags = Switch.align base

def prepare (j : Exact.Journal) : Prepared := ⟨j,Switch.align j,rfl⟩

def extend (p : Prepared) (suffix : Exact.Journal) : Prepared :=
  ⟨p.base ++ suffix, p.flags ++ Switch.align suffix, by simp [p.checked, Switch.align]⟩

/-- Conservative policy. A new commitment invalidates the whole job. -/
def unchanged (p : Prepared) (j : Exact.Journal) :=
  if p.base = j then some p.flags else none

/-- Validate complete captures, then check only the suffix for
disagreements. The owner supplies the authoritative journal. -/
def finish (p : Prepared) (j : Exact.Journal) : Option Flags :=
  if p.base = j.take p.base.length then some (extend p (j.drop p.base.length)).flags
  else none

theorem unchanged_iff (p : Prepared) (j : Exact.Journal) (g : Flags) :
    unchanged p j = some g ↔ p.base = j ∧ g = Switch.align j := by
  unfold unchanged
  split <;> simp_all [p.checked, eq_comm]

theorem finish_iff (p : Prepared) (j : Exact.Journal) (g : Flags) :
    finish p j = some g ↔ p.base <+: j ∧ g = Switch.align j := by
  rw [List.prefix_iff_eq_take, finish]
  split
  · rename_i h
    have e : p.base ++ j.drop p.base.length = j := by
      exact (congrArg (· ++ j.drop p.base.length) h).trans (List.take_append_drop ..)
    rw [(extend p _).checked]
    change some (Switch.align (p.base ++ j.drop p.base.length)) = _ ↔ _
    rw [e]
    rw [Option.some.injEq, and_iff_right h, eq_comm]
  · simp_all

/-- If a restart loses the prepared job, checking the sealed journal
from scratch returns exactly the same flags as a valid extension. -/
theorem restart_iff (p : Prepared) (j : Exact.Journal) :
    finish p j = finish (prepare j) j ↔ p.base <+: j := by
  have stop : finish (prepare j) j = some (Switch.align j) :=
    (finish_iff ..).mpr ⟨List.prefix_rfl,rfl⟩
  rw [stop, finish_iff, and_iff_left rfl]

private theorem growth (j : Exact.Journal) (a : Exact.Attempt) :
    j <+: (Exact.store j a.request a.packet a.cut).2 := by
  unfold Exact.store
  split
  · exact List.prefix_rfl
  · simp only [submit]
    split
    · exact List.prefix_rfl
    · cases a.cut <;> first | exact List.prefix_rfl | exact List.prefix_append ..

theorem grows (j : Exact.Journal) (xs : List Exact.Attempt) :
    j <+: (Exact.runAll Exact.store j xs).2 := by
  induction xs generalizing j with
  | nil => exact List.prefix_rfl
  | cons a xs ih => exact (growth j a).trans (ih _)

theorem finish_live (p : Prepared) (xs : List Exact.Attempt) :
    let j := (Exact.runAll Exact.store p.base xs).2
    finish p j = some (Switch.align j) :=
  (finish_iff ..).mpr ⟨grows _ _,rfl⟩

/-- At activation every committed entry was produced under the first
rule. The guide itself is therefore the correct set of inversion flags. -/
theorem decode_align (j : Exact.Journal) :
    (Switch.align j).map (Evidence.decode recover) = j.map (History.evaluate original) := by
  rw [Switch.align, List.map_map]
  apply List.map_congr_left
  intro e _
  have he := recover_eq e.payload true
  simp only [residual, Bool.true_and, produced, ite_true] at he
  simp [Evidence.decode, History.request, History.evaluate, keep, he]

/-- Instrument the alignment traversal, counting only binding probes. -/
def scan : Exact.Journal → Flags × Nat
  | [] => ([],0)
  | q :: qs =>
    let here := check q.payload
    let tail := scan qs
    (⟨q.session,q.id,q.payload,!here.1⟩ :: tail.1, here.2 + tail.2)

theorem scan_eq (j : Exact.Journal) : scan j = (Switch.align j,(audit j).2) := by
  induction j with
  | nil => rfl
  | cons q qs ih => rw [scan, ih]; rfl

def measured (p : Prepared) (j : Exact.Journal) : Option Flags × Nat :=
  if p.base = j.take p.base.length then
    let s := scan (j.drop p.base.length)
    (some (p.flags ++ s.1),s.2)
  else (none,0)

theorem measured_eq (p : Prepared) (j : Exact.Journal) : (measured p j).1 = finish p j := by
  simp only [measured, finish, scan_eq, extend]
  split <;> rfl

theorem probes (p : Prepared) (s : Exact.Journal) :
    (measured p (p.base ++ s)).2 = (audit s).2 ∧
    (scan p.base).2 + (measured p (p.base ++ s)).2 = (scan (p.base ++ s)).2 := by
  simp [measured, scan_eq, audit_cost]

end StyleRepair.Publication.Handoff

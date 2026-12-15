import Applications.Incremental.Repack
import Examples.StyleReparse

/-! Compare one pairing pass over survivors and new rows with periodic
rebuilding of the editor's ordinary joined tree. -/
namespace StyleRepair.TextEdit.Window.Balance
open Incremental.Cursor Incremental.Splice

def reshape (f : File) := {f with body := f.body.reshape}

def bulk (a b : Cut) (d : Source) : File :=
  ⟨d.scope, Index.bulk a.left d.rows b.right⟩

theorem bulk_eq (a b : Cut) (d : Source) : bulk a b d = reshape (assemble a b d) := by
  simp [bulk, reshape, assemble, Index.bulk_eq, Index.reshape_eq]

theorem reshape_source (f : File) : (reshape f).source = f.source := by
  simp [reshape, File.source, Index.reshape_eq]

theorem reparse_bulk (f : File) (e : Edit UInt8) :
    reparse f e bulk = (reparse f e).map reshape := by
  have helper (a b : Cut) : bulk a b = reshape ∘ assemble a b := funext (bulk_eq a b)
  simp only [reparse, localParse]
  split_ifs <;> simp [Option.map_map, helper]

def count (s : Buffer) := s.file.body.val.info.count
def height (s : Buffer) := s.file.body.val.height

/-- Only an accepted request advances the clock. Rebuild early when
a single edit removes more than half of the rows. -/
def due (period : Nat) (s t : Buffer) : Bool :=
  t.status == .accepted && (t.revision % period == 0 || 2 * count t < count s)

def periodic (period : Nat) (s : Buffer) (p : Patch) : Buffer :=
  let t := update s p
  if due period s t then {t with file := reshape t.file} else t

/-- The direct pass never builds an intermediate fragment tree. Its
result is exactly the tree of the period-one policy, including shape. -/
theorem always (s : Buffer) (p : Patch) : updateWith bulk s p = periodic 1 s p := by
  by_cases stale : s.revision ≠ p.revision
  · simp [periodic, update, updateWith, stale, due]
  cases h : reparse s.file p.edit <;>
    simp [periodic, update, updateWith, stale, reparse_bulk, h, due, Nat.mod_one,
      allows_eq, reshape_source]

theorem periodic_eq (period : Nat) (s : Buffer) (p : Patch) :
    (periodic period s p).editor = (update s p).editor := by
  unfold periodic
  dsimp only
  split <;> simp [Buffer.editor, reshape_source]

theorem correct (period : Nat) {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := ps.foldl (periodic period) (loadSource d k)
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  correct_of_update _ (periodic_eq period) h k ps

theorem bulk_history (ps : List Patch) (s : Buffer) :
    ps.foldl (updateWith bulk) s = ps.foldl (periodic 1) s := by
  rw [show updateWith bulk = periodic 1 from funext fun s => funext (always s)]

end StyleRepair.TextEdit.Window.Balance

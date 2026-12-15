import Applications.Durability.StoreWrite
import Examples.StyleBank

/-! A checkpoint and its continuation. The outer record key identifies
the checkpoint address and position. Compiler keys remain inside. -/
namespace StyleRepair.Publication.Suffix
open Durability Handoff

abbrev Pages := Store Bank.Cell

def wrap (generation : Nat) : Nat → List Bank.Cell → List (Record Bank.Cell)
  | _, [] => []
  | i, x :: xs => ⟨generation,i,x⟩ :: wrap generation (i+1) xs

theorem wrap_length (g i : Nat) (xs : List Bank.Cell) :
    (wrap g i xs).length = xs.length := by
  induction xs generalizing i <;> simp [wrap, *]

theorem wrap_snoc (g i : Nat) (xs : List Bank.Cell) (x : Bank.Cell) :
    wrap g i (xs ++ [x]) = wrap g i xs ++ [⟨g,i+xs.length,x⟩] := by
  induction xs generalizing i with
  | nil => rfl
  | cons a as ih => simp [wrap,ih]; omega

def unwrap (generation : Nat) : Nat → List (Record Bank.Cell) → Option (List Bank.Cell)
  | _, [] => some []
  | i, e :: es =>
    if e.session = generation ∧ e.id = i then
      (unwrap generation (i+1) es).map (e.payload :: ·)
    else none

theorem unwrap_iff (g i : Nat) (es : List (Record Bank.Cell)) (xs : List Bank.Cell) :
    unwrap g i es = some xs ↔ es = wrap g i xs := by
  induction es generalizing i xs with
  | nil => cases xs <;> simp [wrap,unwrap]
  | cons e es ih =>
    rcases e with ⟨a,b,x⟩
    cases xs <;> simp [wrap,unwrap,Option.map_eq_some_iff,ih,and_assoc]
    intro _ _; exact and_comm

structure Disk where
  phase : Bool
  pages : Pages

def reload (d : Disk) : Option Owner := do
  let g ← d.pages.root.checkpoint
  let es ← d.pages.read
  let xs ← unwrap g 0 es
  Bank.decode ⟨d.phase,xs⟩

def Holds (d : Disk) (s : Owner) : Prop :=
  d.phase = (Bank.image s).header ∧
  ∃ g, d.pages.root.checkpoint = some g ∧
    d.pages.Valid (wrap g 0 (Bank.image s).items)

variable {s t : Owner} {d : Disk}

theorem Holds.reload_eq (h : Holds d s) : reload d = some s := by
  obtain ⟨tag,g,ptr,v⟩ := h
  simp [reload,ptr,v.read_eq,(unwrap_iff g 0 _ (Bank.image s).items).mpr rfl,
    tag]
  exact Bank.decode_image s

def save (u : Pages) (s : Owner) : Disk :=
  let v := Bank.image s
  let g := u.next + v.items.length
  ⟨v.header,u.checkpoint (wrap g 0 v.items)⟩

def initial (s : Owner) := save Store.empty s

private theorem saved {u : Pages} {xs} (v : u.Valid xs) (s : Owner) :
    Holds (save u s) s := by
  refine ⟨rfl,u.next+(Bank.image s).items.length,?_,(v.checkpoint _).valid⟩
  simp [save,Store.checkpoint,checkpointPlan,wrap_length]

theorem initial_holds (s : Owner) : Holds (initial s) s := saved Store.valid_empty s

def pending (d u : Disk) : Disk := ⟨d.phase,d.pages.pending u.pages⟩

theorem Holds.save (h : Holds d s) (t : Owner) :
    Holds (pending d (save d.pages t)) s ∧ Holds (save d.pages t) t := by
  obtain ⟨tag,g,ptr,v⟩ := h
  exact ⟨⟨tag,g,ptr,v.pending (v.checkpoint _)⟩,saved v t⟩

/-- The caller supplies the start address of the newly committed block. -/
def retire (u : Disk) (base : Nat) : Disk := ⟨u.phase,u.pages.release base⟩

def compact (d : Disk) (s : Owner) : Disk := retire (save d.pages s) d.pages.next

theorem Holds.compact (h : Holds d s) (t : Owner) : Holds (compact d t) t := by
  obtain ⟨_,_,_,v⟩ := h
  refine ⟨rfl,d.pages.next+(Bank.image t).items.length,?_,v.release _⟩
  simp [Suffix.compact,retire,Suffix.save,Store.release,Store.checkpoint,checkpointPlan,wrap_length]

def push (d : Disk) (x : Bank.Cell) : Disk :=
  let g := d.pages.root.checkpoint.getD 0
  ⟨d.phase,d.pages.append ⟨g,d.pages.count,x⟩⟩

theorem Holds.push (h : Holds d s) (x : Bank.Cell)
    (same : (Bank.image t).header = (Bank.image s).header)
    (items : (Bank.image t).items = (Bank.image s).items ++ [x]) :
    Holds (pending d (push d x)) s ∧ Holds (push d x) t := by
  obtain ⟨tag,g,ptr,v⟩ := h
  let e : Record Bank.Cell := ⟨d.pages.root.checkpoint.getD 0,d.pages.count,x⟩
  have eq : wrap g 0 (Bank.image t).items = wrap g 0 (Bank.image s).items ++ [e] := by
    simp [items,wrap_snoc,e,ptr,v.size,wrap_length]
  exact ⟨⟨tag,g,ptr,v.pending (v.append e)⟩,
    ⟨tag.trans same.symm,g,ptr,eq.symm ▸ (v.append e).valid⟩⟩

end StyleRepair.Publication.Suffix

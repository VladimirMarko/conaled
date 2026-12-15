import Applications.Durability.SnapshotBanks
import Examples.StyleHandoff

/-! Typed representation of either phase of the publication owner.
Only the selected bank is authoritative on restart. -/
namespace StyleRepair.Publication.Bank
open Durability Durability.Publication SnapshotBanks Handoff Switch

abbrev Cell := Record Program ⊕ Record (Program × Bool)
abbrev Image := Snapshot Bool Cell
abbrev Disk := Banks Bool Cell

def image : Owner → Image
  | .first j => ⟨false,j.map Sum.inl⟩
  | .last g => ⟨true,g.map Sum.inr⟩

def decode (v : Image) : Option Owner :=
  if v.header then
    (v.items.mapM Sum.getRight?).map Phase.last
  else
    (v.items.mapM Sum.getLeft?).map Phase.first

private theorem items_iff {X Y : Type} (get : X → Option Y) (put : Y → X)
    (inverse : ∀ x y, get x = some y ↔ x = put y) (xs : List X) (ys : List Y) :
    xs.mapM get = some ys ↔ xs = ys.map put := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys <;> simp [List.mapM_cons, Option.bind_eq_some_iff, inverse, ih, and_comm]

theorem decode_iff (v : Image) (s : Owner) : decode v = some s ↔ v = image s := by
  rcases v with ⟨b,xs⟩
  have left_iff := items_iff (X := Cell) Sum.getLeft? Sum.inl
    (by intro x y; cases x <;> simp) xs
  have right_iff := items_iff (X := Cell) Sum.getRight? Sum.inr
    (by intro x y; cases x <;> simp) xs
  cases b <;> cases s <;>
    simp [decode, image, Option.map_eq_some_iff, left_iff, right_iff]

theorem decode_image (s : Owner) : decode (image s) = some s :=
  (decode_iff ..).mpr rfl

def reload (d : Disk) := decode d.root

end StyleRepair.Publication.Bank

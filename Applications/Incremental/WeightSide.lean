import Applications.Incremental.WeightSplit

/-! A caller retaining only one side of a measured partition need
only join the siblings on that side of its descent. -/
namespace Incremental.Cursor.Weight
variable {A D : Type} {m : Layout A D} {t : Tree A D} {k : Nat}

inductive Side where
  | prefixRows
  | suffixRows

structure Half (A D : Type) where
  tree : Tree A D
  item : A
  offset : Nat
  visits : Nat
  calls : Nat
  copies : Nat

def Half.up (a : Half A D) := {a with visits := a.visits + 1}

def Half.attach (a : Half A D) (z : Result A D) : Half A D :=
  {a with
    tree := z.tree, visits := a.visits + 1,
    calls := a.calls + z.calls, copies := a.copies + z.copies}

def Half.fromLeft (a : Half A D) (s : Side) (r : Tree A D) :=
  match s with
  | .prefixRows => a.up
  | .suffixRows => a.attach (join a.tree r)

def Half.fromRight (a : Half A D) (s : Side) (l : Tree A D) :=
  match s with
  | .prefixRows => a.attach (join l a.tree)
  | .suffixRows => a.up

def side (s : Side) (t : Tree A D) (k : Nat) : Option (Half A D) :=
  match t with
  | .empty => none
  | .leaf a w _ => if k < w then some ⟨.empty,a,k,1,0,0⟩ else none
  | .node _ l r =>
    if k < l.info.width then
      (side s l k).map fun a => a.fromLeft s r
    else
      (side s r (k-l.info.width)).map fun a => a.fromRight s l

structure Projects (a : Half A D) (u : Tree A D) (p : Parts A D) : Prop where
  tree : a.tree = u
  item : a.item = p.item
  offset : a.offset = p.offset
  visits : a.visits = p.visits
  calls : a.calls ≤ p.calls
  copies : a.copies ≤ p.copies

/-- Both sides independently retain the precise trees and covering
leaf. The two ascent costs sum to one full reconstruction. -/
theorem sides {p : Parts A D} (hit : partition t k = some p) :
    ∃ a b, side .prefixRows t k = some a ∧ side .suffixRows t k = some b ∧
      Projects a p.left p ∧ Projects b p.right p ∧
      a.calls + b.calls = p.calls ∧ a.copies + b.copies = p.copies := by
  induction t generalizing k p with
  | empty => contradiction
  | leaf x w e =>
    simp only [partition] at hit
    split at hit
    · rename_i lt
      cases hit
      simp only [side, ite_eq_left lt]
      exact ⟨_,_,rfl,rfl,⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl⟩,
        ⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl⟩,rfl,rfl⟩
    · contradiction
  | node _ l r il ir =>
    simp only [partition] at hit
    simp only [side]
    split at hit
    · rename_i lt
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨a,b,ha,hb,pa,pb,cl,cp⟩ := il hu
      rw [ite_eq_left lt, ite_eq_left lt, ha, hb, Option.map_some, Option.map_some]
      refine ⟨_,_,rfl,rfl,⟨pa.tree,pa.item,pa.offset,?_,?_,?_⟩,
        ⟨?_,pb.item,pb.offset,?_,?_,?_⟩,?_,?_⟩ <;>
        simp only [Half.fromLeft, Half.up, Half.attach, pb.tree, pa.visits, pb.visits] <;> omega
    · rename_i ge
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨a,b,ha,hb,pa,pb,cl,cp⟩ := ir hu
      rw [ite_eq_right ge, ite_eq_right ge, ha, hb, Option.map_some, Option.map_some]
      refine ⟨_,_,rfl,rfl,⟨?_,pa.item,pa.offset,?_,?_,?_⟩,
        ⟨pb.tree,pb.item,pb.offset,?_,?_,?_⟩,?_,?_⟩ <;>
        simp only [Half.fromRight, Half.up, Half.attach, pa.tree, pa.visits, pb.visits] <;> omega

def Side.survivor (s : Side) (p : Parts A D) :=
  match s with
  | .prefixRows => p.left
  | .suffixRows => p.right

theorem project (s : Side) {p : Parts A D} (hit : partition t k = some p) :
    ∃ a, side s t k = some a ∧ Projects a (s.survivor p) p := by
  obtain ⟨a,b,ha,hb,pa,pb,_⟩ := sides hit
  cases s
  · exact ⟨a,ha,pa⟩
  · exact ⟨b,hb,pb⟩

theorem Projects.balanced {a : Half A D} {p : Parts A D} {s : Side}
    (h : Projects a (s.survivor p) p) (d : Divides m t k p) : Balanced m a.tree := by
  rw [h.tree]
  cases s
  · exact d.left
  · exact d.right

end Incremental.Cursor.Weight

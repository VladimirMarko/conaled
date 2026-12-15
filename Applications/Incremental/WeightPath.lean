import Applications.Incremental.WeightJoin

/-! An ordered context of surviving siblings, before a replacement
fragment has been accepted. Reassembly can change shape. -/
namespace Incremental.Cursor.Weight
open Tree
variable {A D : Type} {m : Layout A D} {t : Tree A D}

inductive Path (A D : Type) where
  | hole
  | left (sibling : Tree A D) (inner : Path A D)
  | right (inner : Path A D) (sibling : Tree A D)
  | compose (outer inner : Path A D)

def Path.frames : Path A D → Nat
  | .hole => 0
  | .left _ p | .right p _ => p.frames + 1
  | .compose p q => p.frames + q.frames

def plus (x y : Result A D) : Result A D :=
  ⟨y.tree,x.calls+y.calls,x.copies+y.copies⟩

def plug : Path A D → Tree A D → Result A D
  | .hole, t => ⟨t,0,0⟩
  | .left a p, t =>
    let x := plug p t
    plus x (join a x.tree)
  | .right p b, t =>
    let x := plug p t
    plus x (join x.tree b)
  | .compose p q, t =>
    let x := plug q t
    plus x (plug p x.tree)

inductive Fits (m : Layout A D) : Path A D → List A → List A → Prop where
  | hole : Fits m .hole [] []
  | left {a : Tree A D} {p xs ys} : Balanced m a → Fits m p xs ys →
      Fits m (.left a p) (a.items ++ xs) ys
  | right {b : Tree A D} {p xs ys} : Fits m p xs ys → Balanced m b →
      Fits m (.right p b) xs (ys ++ b.items)
  | compose {p q xs ys} : Fits m p xs [] → Fits m q [] ys →
      Fits m (.compose p q) xs ys

structure Installed (m : Layout A D) (t : Tree A D) (n : Nat) (z : Result A D) : Prop where
  balanced : Balanced m z.tree
  grows : t.info.count ≤ z.tree.info.count
  calls : z.calls ≤ n * (1 + rank z.tree.info.count)
  copies : z.copies ≤ 3*z.calls

variable {p : Path A D} {xs ys : List A}

private theorem Installed.add {i j : Nat} {a b : Result A D} (l : Installed m t i a)
    (r : Installed m a.tree j b) : Installed m t (i+j) (plus a b) := by
  refine ⟨r.balanced,l.grows.trans r.grows,?_,?_⟩
  · have h := Nat.mul_le_mul_left i (Nat.add_le_add_left (rank_mono r.grows) 1)
    rw [Nat.add_mul]
    exact Nat.add_le_add (l.calls.trans h) r.calls
  · exact (Nat.add_le_add l.copies r.copies).trans (Nat.mul_add _ _ _).ge

private theorem installed_join {a b : Tree A D} (ha : Balanced m a) (hb : Balanced m b)
    (small : t.info.count ≤ a.info.count + b.info.count) :
    Installed m t 1 (join a b) := by
  have h := join_spec ha hb
  refine ⟨h.balanced,by rw [h.count ha hb]; exact small,?_,h.copies⟩
  rw [Nat.one_mul,h.count ha hb]
  have := h.calls
  have := rank_mono (show max a.info.count b.info.count ≤ a.info.count + b.info.count by omega)
  omega

theorem Fits.plug_spec (h : Fits m p xs ys) (ht : Balanced m t) :
    Installed m t p.frames (plug p t) ∧ (plug p t).tree.items = xs ++ t.items ++ ys := by
  induction h generalizing t with
  | hole => exact ⟨⟨ht,le_rfl,by simp [plug,Path.frames],le_rfl⟩,by simp [plug]⟩
  | left ha _ ih =>
    obtain ⟨s,eq⟩ := ih ht
    refine ⟨s.add (installed_join ha s.balanced (Nat.le_add_left ..)),?_⟩
    simp [plug,plus,(join_spec ha s.balanced).rows,eq,List.append_assoc]
  | right _ hb ih =>
    obtain ⟨s,eq⟩ := ih ht
    refine ⟨s.add (installed_join s.balanced hb (Nat.le_add_right ..)),?_⟩
    simp [plug,plus,(join_spec s.balanced hb).rows,eq,List.append_assoc]
  | compose _ _ il ir =>
    obtain ⟨s,eq⟩ := ir ht
    obtain ⟨u,rows⟩ := il s.balanced
    rw [Path.frames,Nat.add_comm]
    exact ⟨s.add u,by simp [plug,plus,rows,eq,List.append_assoc]⟩

/-- A single selected occurrence in the original tree. -/
inductive Focus (m : Layout A D) : Path A D → Tree A D → Prop where
  | leaf (x : A) : Focus m .hole (single m x)
  | left {a b p} : Focus m p b → Close a.info.count b.info.count →
      Focus m (.left a p) (cat a b)
  | right {a b p} : Focus m p a → Close a.info.count b.info.count →
      Focus m (.right p b) (cat a b)

/-- Plain path copy, changing no branch choices. -/
def plain (x : Tree A D) : Path A D → Tree A D
  | .hole => x
  | .left a p => cat a (plain x p)
  | .right p b => cat (plain x p) b
  | .compose p q => plain (plain x q) p

private theorem close_join {a b : Tree A D} (c : Close a.info.count b.info.count) :
    join a b = ⟨cat a b,1,1⟩ := by
  simp [join,Nat.ne_of_gt c.1,Nat.ne_of_gt c.2.1,c.2.2.1,c.2.2.2]

theorem Focus.singleton (h : Focus m p t) (x : A) :
    (plain (single m x) p).info.count = t.info.count ∧
    plug p (single m x) = ⟨plain (single m x) p,p.frames,p.frames⟩ := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | @left a b p _ c ih =>
    have h : Close a.info.count (plain (single m x) p).info.count := by rwa [ih.1]
    rw [plug,ih.2]
    exact ⟨congrArg (a.info.count + ·) ih.1,by simp only [close_join h]; rfl⟩
  | @right a b p _ c ih =>
    have h : Close (plain (single m x) p).info.count b.info.count := by rwa [ih.1]
    rw [plug,ih.2]
    exact ⟨congrArg (· + b.info.count) ih.1,by simp only [close_join h]; rfl⟩

end Incremental.Cursor.Weight

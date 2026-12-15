import Applications.Incremental.Reach.Crossing

/-! Maintain both orientations under arbitrary edits. Every prefix
yields the same full answer as independent path semantics. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}
variable {s : Vertex n} {e : Edges n} {f : Forest n}

def flipEdge (a : Edit n) : Edit n := ⟨a.dst,a.src,a.present⟩

def Backward (g r : Rows n) := ∀ i j, edges r j i ↔ edges g i j

theorem Backward.install {g r : Rows n} (h : Backward g r) (a : Edit n) :
    Backward (install g a) (install r (flipEdge a)) := by
  intro i j
  rw [edges_install,edges_install]
  simp only [revise,flipEdge,h i j,and_comm]

def fixTree (s : Vertex n) (g r : Rows n) (t : Forest n) (a : Edit n) : Forest n :=
  repairTree (fun _ => selective s g r t a) g t a

theorem fixTree_spec {g r : Rows n} (h : Certified s (edges g) f) (a : Edit n)
    (back : Backward (install g a) r) :
    Certified s (edges (install g a)) (fixTree s (install g a) r f a) := by
  exact repairTree_spec h a fun del _ => (selective_spec (edges_install g a) back h del).1

def arcs (g : Rows n) := (List.finRange n).flatMap fun i =>
  (lookup g i).map fun j => (j,i)

def incomingRows (g : Rows n) : Rows n :=
  accum (fun xs x => x::xs) (Vector.replicate n []) (arcs g)

theorem incomingRows_spec (g : Rows n) : Backward g (incomingRows g) := by
  intro i j
  unfold incomingRows edges
  rw [accum_lookup]
  simp [lookup,arcs,valuesAt]

structure Guide (n : Nat) extends Forest n where
  rows : Rows n
  back : Rows n

def Guide.Ready (s : Vertex n) (g : Rows n) (x : Guide n) :=
  x.rows = g ∧ Backward g x.back ∧ Certified s (edges g) x.toForest

def Guide.next (s : Vertex n) (x : Guide n) (a : Edit n) : Guide n :=
  let g := install x.rows a
  let r := install x.back (flipEdge a)
  ⟨fixTree s g r x.toForest a,g,r⟩

abbrev guided (s : Vertex n) : Stateful.Ops (edits n) (replacement (Marks n)) where
  State := Guide n
  init g := ⟨discover s g,g,incomingRows g⟩
  observe x := x.seen
  repair x a :=
    let z := Guide.next s x a
    (z,z.seen)

theorem guided_laws (s : Vertex n) :
    Stateful.Laws (answer s) (guided s) (Guide.Ready s) where
  init g := ⟨rfl,incomingRows_spec g,discover_spec s g⟩
  repair g z a h := by
    obtain ⟨rfl,back,cert⟩ := h
    exact ⟨rfl,back.install a,fixTree_spec cert a (back.install a)⟩
  observe g z h := marked_injective (h.2.2.exact_set.trans (marked_answer s g).symm)
  boundary _ _ _ _ := rfl

theorem guided_history (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := guided s
    op.observe (op.replay (op.init g) xs) = answer s (xs.foldl install g) :=
  (guided_laws s).replay g _ ((guided_laws s).init g) xs

end Incremental.Reach

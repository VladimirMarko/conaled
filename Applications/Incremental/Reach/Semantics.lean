import Applications.Incremental.Growth
import Applications.Dijkstra.Store

/-! Directed edges with total assignments. Keep the independent
finite path relation separate from the executable adjacency lists. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}

abbrev Vertex (n : Nat) := Fin n
abbrev Edges (n : Nat) := Vertex n → Vertex n → Prop
abbrev Marks (n : Nat) := Store n Bool
abbrev Rows (n : Nat) := Store n (List (Vertex n))

def marked (v : Marks n) : Set (Vertex n) := {i | lookup v i = true}
def edges (a : Rows n) : Edges n := fun i j => j ∈ lookup a i

def step (s : Vertex n) (e : Edges n) : Set (Vertex n) →o Set (Vertex n) where
  toFun x := {v | v = s ∨ ∃ u ∈ x, e u v}
  monotone' := by
    intro x y h v hv
    rcases hv with hs | ⟨u,hu,he⟩
    · exact .inl hs
    · exact .inr ⟨u,h hu,he⟩

def paths (s : Vertex n) (e : Edges n) : Set (Vertex n) := ReflTransGen e s

theorem paths_le {s : Vertex n} {e : Edges n} {x : Set (Vertex n)}
    (h : step s e x ≤ x) : paths s e ≤ x := by
  intro v hv
  induction hv with
  | refl => exact h (.inl rfl)
  | tail _ last ih => exact h (.inr ⟨_,ih,last⟩)

theorem step_paths (s : Vertex n) (e : Edges n) : step s e (paths s e) = paths s e := by
  ext v
  constructor
  · rintro (rfl|⟨u,hu,he⟩)
    · exact .refl
    · exact ReflTransGen.tail hu he
  · exact ReflTransGen.cases_tail

theorem lfp_eq (s : Vertex n) (e : Edges n) : (step s e).lfp = paths s e :=
  le_antisymm ((step s e).lfp_le (step_paths s e).le) (paths_le (step s e).map_lfp.le)

structure Edit (n : Nat) where
  src : Vertex n
  dst : Vertex n
  present : Bool
  deriving Repr

def revise (e : Edges n) (a : Edit n) : Edges n := fun i j =>
  if i = a.src ∧ j = a.dst then a.present = true else e i j

def install (g : Rows n) (a : Edit n) : Rows n :=
  let row := lookup g a.src
  let next := if a.present then if a.dst ∈ row then row else a.dst::row
              else row.filter (· != a.dst)
  write g a.src next

theorem edges_install (g : Rows n) (a : Edit n) :
    edges (install g a) = revise (edges g) a := by
  funext i j
  by_cases h : i = a.src
  · subst i
    by_cases h' : j = a.dst <;> cases b : a.present <;>
      simp [edges,install,lookup_write,revise,h',b] <;> grind
  · simp [edges,install,lookup_write,revise,h,Ne.symm h]

theorem step_mono {e f : Edges n} (h : e ≤ f) (s : Vertex n) :
    step s e ≤ step s f := by
  intro x v hv
  rcases hv with rfl|⟨u,hu,he⟩
  · exact .inl rfl
  · exact .inr ⟨u,hu,h u v he⟩

theorem insert_le (e : Edges n) {a : Edit n} (h : a.present = true) :
    e ≤ revise e a := by
  intro i j he
  simp [revise,h,he]

theorem insertion_seed (s : Vertex n) (e : Edges n) {a : Edit n} (h : a.present = true) :
    Growth.Seed (step s (revise e a)) (paths s e) := by
  rw [← lfp_eq]
  exact Growth.growth (step_mono (insert_le e h) s)

theorem delete_le (e : Edges n) {a : Edit n} (h : a.present = false) :
    revise e a ≤ e := by
  intro i j he
  unfold revise at he
  split at he
  · simp [h] at he
  · exact he

theorem paths_mono (s : Vertex n) {e f : Edges n} (h : e ≤ f) :
    paths s e ≤ paths s f := by
  rw [← lfp_eq,← lfp_eq]
  exact OrderHom.lfp.monotone (step_mono h s)

theorem unchanged_delete (s : Vertex n) (e : Edges n) {a : Edit n} (h : a.present = false) :
    paths s (revise e a) = paths s e ↔ a.src ∉ paths s e ∨ a.dst ∈ paths s (revise e a) ∨
      ¬e a.src a.dst := by
  constructor
  · intro eq
    rw [eq]
    by_cases hu : a.src ∈ paths s e
    · by_cases he : e a.src a.dst
      · exact .inr (.inl (ReflTransGen.tail hu he))
      · exact .inr (.inr he)
    · exact .inl hu
  · intro alt
    refine le_antisymm (paths_mono s (delete_le e h)) ?_
    intro v hv
    induction hv with
    | refl => exact .refl
    | @tail u v pre last ih =>
      by_cases he : u = a.src ∧ v = a.dst
      · obtain ⟨rfl,rfl⟩ := he
        rcases alt with hu|hv|no
        · exact False.elim (hu pre)
        · exact hv
        · exact False.elim (no last)
      · exact ReflTransGen.tail ih (by simpa [revise,he] using last)

theorem frontier (s : Vertex n) (e : Edges n) {a : Edit n} (h : a.present = true)
    (v : Vertex n) :
    v ∈ step s (revise e a) (paths s e) \ paths s e ↔
    a.src ∈ paths s e ∧ v = a.dst ∧ v ∉ paths s e := by
  constructor
  · rintro ⟨new,old⟩
    rcases new with rfl | ⟨i,hi,hv⟩
    · exact False.elim (old .refl)
    · unfold revise at hv
      split at hv
      · rename_i hit
        exact ⟨hit.1 ▸ hi,hit.2,old⟩
      · exact False.elim (old (ReflTransGen.tail hi hv))
  · rintro ⟨hs,rfl,no⟩
    exact ⟨.inr ⟨a.src,hs,by simp [revise,h]⟩,no⟩

end Incremental.Reach

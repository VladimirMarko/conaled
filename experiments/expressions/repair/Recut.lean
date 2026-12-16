import Repair
open Lean Frontier AuthorSource SquareKit.Internal.GraphArtifactEquality
namespace Repair

theorem table {s t : AuthorSource.Snapshot} {rs es ns : List Name}
    (ok : verify s t rs es ns = true) : Certificate s t rs es (· ∈ ns) := by
  obtain ⟨r,g⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨fun _ i => of_decide_eq_true (List.all_eq_true.mp r _ i), ?_⟩
  intro n i
  obtain ⟨a,x,h,l,e,k⟩ := local_sound (List.all_eq_true.mp g _ i)
  exact ⟨a,x,h,l,e,fun m j f => (List.mem_append.mp (k m j)).resolve_right f⟩

def matchesRow (s t : Snapshot) (n : Name) : Bool :=
  match s n, t n with
  | some a, some b => constantEq a b
  | _, _ => false

theorem matchesRow_sound {s t : Snapshot} {n : Name}
    (h : matchesRow s t n = true) : s n = t n := by
  unfold matchesRow at h
  split at h
  next a b x y => rw [x, y, constantEq_sound h]
  · contradiction

def checkCut (s : Snapshot) (lost : List Name) (n : Name) : Bool :=
  if lost.isEmpty then true else
  match s n with
  | none => false
  | some a => (children a).all (fun m => !(lost.contains m))

def recheck (s t u v : Snapshot) (roots ends old post dirty : List Name) : Bool :=
  let lost := old.filter (fun m => !post.contains m)
  roots.all (post.contains ·) && post.all fun n =>
    if dirty.contains n then agrees u v (post ++ ends) n
    else old.contains n && matchesRow s u n && matchesRow t v n && checkCut s lost n

theorem checked {s t u v : Snapshot} {roots ends old post dirty : List Name}
    (ok : Certificate s t roots ends (· ∈ old))
    (h : recheck s t u v roots ends old post dirty = true) :
    Certificate u v roots ends (· ∈ post) := by
  simp only [recheck, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  have stable (n : Name) (i : n ∈ post) (f : n ∉ dirty) := by
    have z := h.2 n i
    simp only [f, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at z
    exact z
  apply ok.repair (fun n => n ∈ dirty)
  · intro n i f
    obtain ⟨⟨⟨a,b⟩,c⟩,_⟩ := stable n i f
    exact ⟨a,(matchesRow_sound b).symm,(matchesRow_sound c).symm⟩
  · intro n a es i f x e m j k
    have cut := (stable n i f).2
    simp [checkCut,x] at cut
    unfold edges at e
    split at e
    · cases e
      exact cut.elim (fun yes => yes m k) (fun yes => (yes m j).resolve_left (fun no => no k))
    · contradiction
  · intro n i d
    have z := h.2 n i
    simp only [d, ↓reduceIte] at z
    obtain ⟨a,x,l,r,e,out⟩ := local_sound z
    exact ⟨a,x,l,r,e,fun m j f => (List.mem_append.mp (out m j)).resolve_right f⟩
  · exact h.1
end Repair

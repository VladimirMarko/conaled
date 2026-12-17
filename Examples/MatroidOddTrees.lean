import Applications.Matroid.OddTrees
import Applications.Kruskal.Basic

/-! # Counting labelled trees independently and running the binary solver -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidOddTrees
open Applications.Matroid Graphic ColumnReduction Set

section Comparison
open Function
variable {E : Type*} {n : ℕ} (g : E → Fin (n+1) × Fin (n+1))
  (name : Fin (n+1) → ℤ) (w : E → ℤ)

def triple (e : E) : Kruskal.Edge := (name (g e).1,name (g e).2,w e)

local notation "vs" => List.map name (List.finRange (n+1))
local notation "links" => triple g name w

variable (hn : Injective name)
include hn

/-- Connectivity forgets weights and multiplicity, so this comparison
allows repeated labels and even identical weighted triples. -/
theorem reach_iff_kruskal (xs : List E) (a b : Fin (n+1)) :
    Reach g (labels xs) a b ↔ Kruskal.Reach vs (xs.map links) (name a) (name b) := by
  have hm (i) : name i ∈ vs := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  constructor
  · intro h
    induction h with
    | rel u v h =>
      obtain ⟨e,he,hg⟩ := h
      exact Connectivity.ListPartition.Connected.edge (hm u) (hm v) (List.mem_map.mpr
        ⟨links e,List.mem_map.mpr ⟨e,he,rfl⟩,by simp [triple,Kruskal.source,Kruskal.target,hg]⟩)
    | refl => exact Connectivity.ListPartition.Connected.refl (hm _)
    | symm _ _ _ ih => exact Connectivity.ListPartition.Connected.symm ih
    | trans _ _ _ _ _ ih ij => exact Connectivity.ListPartition.Connected.trans ih ij
  have hback {u v} (h : Kruskal.Reach vs (xs.map links) u v) :
      Reach g (labels xs) (invFun name u) (invFun name v) := by
    have hi := leftInverse_invFun hn
    have hr := equivalence g (labels xs)
    induction h with
    | refl => exact hr.refl _
    | edge _ _ he =>
      obtain ⟨t,ht,he⟩ := List.mem_map.mp he
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp ht
      simp [Kruskal.source,Kruskal.target,triple] at he
      rw [← he.1,← he.2,hi,hi]
      exact edge g he'
    | symm _ ih => exact hr.symm ih
    | trans _ _ ih ij => exact hr.trans ih ij
  intro h
  simpa only [leftInverse_invFun hn a,leftInverse_invFun hn b] using hback h

/-- To erase an edge by its weighted triple, that triple must identify
its label. A duplicate-free enumeration then represents a tree precisely
when it satisfies the Kruskal spanning-edges predicate. -/
theorem tree_iff_kruskal (ht : Injective links) (xs : List E) (hx : xs.Nodup) :
    Tree g (labels xs) ↔ Kruskal.SpanningEdges vs (xs.map links) := by
  classical
  have hm (i) : name i ∈ vs := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have he (e : E) : labels (xs.erase e) = labels xs \ {e} := by
    ext
    simp [hx.mem_erase_iff,and_comm]
  rw [tree_iff]
  constructor
  · rintro ⟨hc,hf⟩
    refine ⟨List.ne_nil_of_mem (hm 0),⟨(List.nodup_finRange _).map hn,?_,hx.map ht,?_⟩,?_⟩
    · intro t ht'
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht'
      exact ⟨hm _,hm _⟩
    · intro t ht'
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp ht'
      rw [← List.map_erase ht]
      exact mt (reach_iff_kruskal g name w hn (xs.erase e) (g e).1 (g e).2).mpr
        (by rw [he]; exact hf e he')
    intro u hu v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact (reach_iff_kruskal g name w hn xs a b).mp (hc a b)
  rintro ⟨_,⟨_,_,_,hf⟩,hc⟩
  refine ⟨fun a b ↦ (reach_iff_kruskal g name w hn xs a b).mpr (hc _ (hm a) _ (hm b)),?_⟩
  intro e he'
  rw [← he,reach_iff_kruskal g name w hn,List.map_erase ht]
  exact hf _ (List.mem_map.mpr ⟨e,he',rfl⟩)

end Comparison

def links {E : Type*} (_ : E) : Fin 2 × Fin 2 := (0,1)

/-- Every edge joins the two vertices, so connected means nonempty. -/
theorem connected_links {E : Type*} (S : Set E) : Connected links S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he : (0 : Fin 2) = 1 := Reach.lift links (R := Eq)
      ⟨fun _ ↦ rfl,Eq.symm,Eq.trans⟩ (fun e he ↦ (hn ⟨e,he⟩).elim) (h 0 1)
    contradiction
  rintro ⟨e,he⟩ a b
  have h : Reach links S 0 1 := edge links he
  have hr := equivalence links S
  fin_cases a <;> fin_cases b
  · exact hr.refl _
  · exact h
  · exact hr.symm h
  · exact hr.refl _

theorem singleton_tree {E : Type*} (i : E) : Tree links {i} := by
  refine ⟨(connected_links _).mpr (singleton_nonempty _),?_⟩
  intro B hB hs
  obtain ⟨b,hb⟩ := (connected_links _).mp hB
  have he : b = i := hs hb
  exact singleton_subset_iff.mpr (he ▸ hb)

/-- Direct counting by singleton edge sets, independent of the parity theorem. -/
theorem count_links {E : Type*} (S : Set E) : avoidingTrees links S = Sᶜ.ncard := by
  let pick : ↥(Sᶜ) → {B // Tree links B ∧ Disjoint B S} := fun e ↦
    ⟨{e.val},singleton_tree e.val,disjoint_singleton_left.mpr e.property⟩
  have hi : Function.Injective pick := by
    intro e f h
    exact Subtype.ext (singleton_injective (congrArg Subtype.val h : ({e.val} : Set E) = {f.val}))
  have hs : Function.Surjective pick := by
    rintro ⟨B,hB,hd⟩
    obtain ⟨b,hb⟩ := (connected_links _).mp hB.1
    exact ⟨⟨b,disjoint_left.mp hd hb⟩,Subtype.ext (Subset.antisymm (singleton_subset_iff.mpr hb)
      (hB.2 ((connected_links _).mpr (singleton_nonempty b)) (singleton_subset_iff.mpr hb)))⟩
  exact (Nat.card_congr (Equiv.ofBijective pick ⟨hi,hs⟩)).symm

theorem counts :
    avoidingTrees links (∅ : Set (Fin 2)) = 2 ∧
    avoidingTrees links ({0} : Set (Fin 2)) = 1 ∧
    avoidingTrees links (univ : Set (Fin 2)) = 0 := by
  have he : ({0} : Set (Fin 2))ᶜ = {1} := by ext i; fin_cases i <;> decide
  simp [count_links,he]

theorem tied : oddTreeMask links (fun _ : Fin 2 ↦ 1) [0,1] = some [0] := by
  rw [oddTreeMask,optimalMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem repeated : oddTreeMask links (fun _ : Fin 2 ↦ 1) [1,0,1] = some [1] := by
  rw [oddTreeMask,optimalMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem optimum :
    labels [0] ∈ Optimization.minimizers {T : Set (Fin 2) | Odd (avoidingTrees links T)}
      (labelCost (fun _ ↦ 1)) :=
  (oddTreeMask_optimal links _ _ (by decide +kernel) tied).2

/-- The loop is cheap to forbid. The bridge must stay available. -/
def bridge : Fin 3 → Fin 3 × Fin 3 := ![(0,0),(0,1),(1,2)]

theorem signed_bridge : oddTreeMask bridge ![-1,-5,2] [0,1,2] = some [0] := by
  rw [oddTreeMask,optimalMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem isolated : oddTreeMask (fun _ : Fin 1 ↦ ((0 : Fin 2),(0 : Fin 2))) (fun _ ↦ 0)
    [0] = none := by
  rw [oddTreeMask]
  decide +kernel

theorem singleton_vertex :
    oddTreeMask (fun _ : Fin 1 ↦ ((0 : Fin 1),(0 : Fin 1))) (fun _ ↦ -1) [0] = some [0] := by
  rw [oddTreeMask,optimalMask,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem isolated_count : avoidingTrees (fun _ : Fin 1 ↦ ((0 : Fin 2),(0 : Fin 2))) ∅ = 0 :=
  no_trees _ ((oddTreeMask_none _ _ [0] (by decide +kernel)).mp isolated) _

/-- With distinct triple encodings, either one-edge tree is accepted
by the list-based spanning test as well. -/
theorem kruskal_single (i : Fin 2) :
    Kruskal.SpanningEdges ((List.finRange 2).map (fun j ↦ (j.val : ℤ)))
      ([i].map (triple links (fun j ↦ j.val) (fun e ↦ e.val))) := by
  have hn : Function.Injective (fun j : Fin 2 ↦ (j.val : ℤ)) := by
    intro a b h
    exact Fin.ext (by simpa using h)
  have ht : Function.Injective (triple links (fun j ↦ j.val) (fun e : Fin 2 ↦ e.val)) := by
    intro a b h
    exact Fin.ext (by simpa [triple,links] using h)
  apply (tree_iff_kruskal links _ _ hn ht [i] (by simp)).mp
  simpa [labels] using singleton_tree i

/-- A path with two labelled copies of every edge. -/
def doubled (e : Fin 32) : Fin 17 × Fin 17 :=
  (⟨e.val % 16,by omega⟩,⟨e.val % 16 + 1,by omega⟩)

#eval show IO Unit from do
  unless oddTreeMask bridge ![-1,-5,2] [0,1,2] == some [0] do
    throw <| IO.userError "A bridge must survive"
  let answer := oddTreeMask doubled (fun _ ↦ 1) (List.finRange 32)
  unless answer.map (List.map Fin.val) == some (List.range 16) do
    throw <| IO.userError "Expected to forbid the first copy of each edge"

end Examples.MatroidOddTrees

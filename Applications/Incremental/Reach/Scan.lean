import Applications.Incremental.Reach.Semantics

/-! Read only the previous marks within a round. Writes accumulate
in a separate result vector, including the source at every round. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}

theorem marked_injective : Function.Injective (marked (n := n)) := by
  intro a b h
  apply Vector.ext
  intro i hi
  apply Bool.eq_iff_iff.mpr
  exact Set.ext_iff.mp h ⟨i,hi⟩

def clear (n : Nat) : Marks n := Vector.replicate n false

theorem marked_clear (n : Nat) : marked (clear n) = ∅ := by
  ext i
  simp [marked,clear,lookup]

def flag (v : Marks n) (j : Vertex n) := write v j true

theorem mem_flag (v : Marks n) (j i : Vertex n) :
    i ∈ marked (flag v j) ↔ i = j ∨ i ∈ marked v := by
  simp [flag,marked,lookup_write]; grind

theorem card_flag {v : Marks n} {j : Vertex n} (h : j ∉ marked v) :
    (marked (flag v j)).ncard = (marked v).ncard + 1 := by
  have e : marked (flag v j) = insert j (marked v) := Set.ext fun i => mem_flag _ _ _
  rw [e,Set.ncard_insert_of_notMem h]

theorem card_le (v : Marks n) : (marked v).ncard ≤ n := by
  simpa [Vertex] using Set.ncard_le_card (marked v)

def addRow : List (Vertex n) → Marks n → Marks n × Nat
  | [],v => (v,0)
  | i::is,v =>
    let b := addRow is (flag v i)
    (b.1,b.2+1)

theorem addRow_spec (row : List (Vertex n)) (v : Marks n) :
    (∀ j, j ∈ marked (addRow row v).1 ↔ j ∈ marked v ∨ j ∈ row) ∧
    (addRow row v).2 = row.length := by
  induction row generalizing v with
  | nil => simp [addRow]
  | cons a row ih =>
    obtain ⟨p,q⟩ := ih (flag v a)
    simp [addRow,p,q,mem_flag,or_left_comm,or_assoc]

open Incremental.Growth

/-- Rows expanded and successor cells examined within those rows. -/
structure Traffic where
  active : Nat
  edges : Nat

instance : Zero Traffic := ⟨⟨0,0⟩⟩
instance : Add Traffic := ⟨fun a b => ⟨a.active + b.active, a.edges + b.edges⟩⟩

def scan (g : Rows n) (v : Marks n) :
    List (Vertex n) → Round (Marks n) Traffic → Round (Marks n) Traffic
  | [],z => z
  | i::is,z =>
    if lookup v i then
      let a := addRow (lookup g i) z.answer
      scan g v is ⟨a.1,z.work.active+1,z.work.edges+a.2⟩
    else scan g v is z

theorem scan_spec (g : Rows n) (v : Marks n) (is : List (Vertex n)) (z : Round (Marks n) Traffic)
    (j : Vertex n) :
    j ∈ marked (scan g v is z).answer ↔
      j ∈ marked z.answer ∨ ∃ i ∈ is, i ∈ marked v ∧ edges g i j := by
  induction is generalizing z with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan]
    split
    · rename_i e
      have ha : a ∈ marked v := e
      rw [ih]
      simp only [(addRow_spec _ _).1,List.mem_cons,edges]
      grind
    · rename_i e
      have ha : a ∉ marked v := e
      rw [ih]
      simp only [List.mem_cons]
      grind

theorem scan_cost (g : Rows n) (v : Marks n) (is : List (Vertex n)) (z : Round (Marks n) Traffic) :
    let rows := is.filter (lookup v)
    (scan g v is z).work.active = z.work.active + rows.length ∧
    (scan g v is z).work.edges =
      z.work.edges + (rows.map fun i => (lookup g i).length).sum := by
  induction is generalizing z with
  | nil => simp [scan]
  | cons i is ih =>
    by_cases h : lookup v i = true
    · simp [scan,h,(ih _).1,(ih _).2,(addRow_spec _ _).2,add_assoc,add_comm]
    · simpa [scan,h] using ih z

def round (s : Vertex n) (g : Rows n) (v : Marks n) :=
  scan g v (List.finRange n) ⟨flag (clear n) s,0,0⟩

theorem round_eq (s : Vertex n) (g : Rows n) (v : Marks n) :
    marked (round s g v).answer = step s (edges g) (marked v) := by
  ext j
  rw [round,scan_spec]
  simp [mem_flag,marked_clear]; rfl

theorem round_cost (s : Vertex n) (g : Rows n) (v : Marks n) :
    let rows := (List.finRange n).filter (lookup v)
    (round s g v).work.active = rows.length ∧
    (round s g v).work.edges = (rows.map fun i => (lookup g i).length).sum := by
  simpa [round] using scan_cost g v (List.finRange n) ⟨flag (clear n) s,0,0⟩


def solve (s : Vertex n) (g : Rows n) (v : Marks n) :=
  iterate (round s g) (n+1) v

theorem solve_eq (s : Vertex n) (g : Rows n) (v : Marks n)
    (h : Seed (step s (edges g)) (marked v)) :
    marked (solve s g v).answer = paths s (edges g) ∧ (solve s g v).rounds ≤ n+1 := by
  rw [← lfp_eq]
  simpa [solve,Vertex] using iterate_set marked marked_injective _ (round_eq s g) v h

end Incremental.Reach

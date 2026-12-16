import Applications.Incremental.Reach.IndexedGraph

/-! Keep one credit counter for each ordered row. Switch representations once
the accumulated charge for long searches covers building the index. -/

namespace Incremental.Reach
open Dijkstra.Store
variable {n : Nat}

namespace Promotion

structure Search (n : Nat) where
  row : List (Vertex n)
  found : Bool
  depth : Nat

/-- Allow sharing of unchanged suffixes. Count only skipped elements. -/
def find (x : Vertex n) (add : Bool) : List (Vertex n) → Search n
  | [] => ⟨[],false,0⟩
  | whole@(y::ys) =>
    if y == x then ⟨if add then whole else ys,true,0⟩ else
      let z := find x add ys
      ⟨if add || !z.found then whole else y::z.row,z.found,z.depth+1⟩

theorem find_spec (x : Vertex n) (b : Bool) (xs : List (Vertex n)) :
    let r := find x b xs
    (r.found = true ↔ x ∈ xs) ∧
      r.row = (if b then xs else xs.erase x) ∧ r.depth = xs.idxOf x := by
  induction xs with
  | nil => simp [find]
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp [find]
    · by_cases m : x ∈ ys
      · have g := ih.1.mpr m
        cases b <;> simp [find,e,Ne.symm e,g,ih.2.1,ih.2.2,m]
      · have g := mt ih.1.mp m
        simp [find,e,Ne.symm e,g,ih.2.2,m,List.erase_of_not_mem]

def adjust (x : Vertex n) (b : Bool) (xs : List (Vertex n)) :=
  let z := find x b xs
  (if b && !z.found then x::xs else z.row,z.depth)

theorem adjust_eq (x : Vertex n) (b : Bool) {xs : List (Vertex n)} (h : xs.Nodup) :
    (adjust x b xs).1 = Adjacency.assign x b xs := by
  have t := find_spec x b xs
  by_cases m : x ∈ xs
  · cases b <;> simp [adjust,t.1.mpr m,t.2.1,Adjacency.assign,h.erase_eq_filter,m]
  · cases b <;> simp [adjust,mt t.1.mp m,t.2.1,Adjacency.assign,h.erase_eq_filter,m]

def price (n : Nat) := 12*n+4

def row (x : Vertex n) (b : Bool) (c : Nat) : Adjacency n → Adjacency n × Nat
  | .indexed d => (Adjacency.update x b (.indexed d),c)
  | .repeated xs =>
    let (ys,k) := adjust x b xs
    let total := c+(k-10)
    (if price n ≤ total then Adjacency.build ys else .repeated ys,total)

theorem row_ok (x : Vertex n) (b : Bool) (c : Nat) {r : Adjacency n} {xs : List (Vertex n)}
    (hr : Adjacency.Represents r xs) (h : xs.Nodup) :
    Adjacency.Represents (row x b c r).1 (Adjacency.assign x b xs) := by
  cases r with
  | indexed => exact Adjacency.update_ok hr x b
  | repeated ys =>
    cases (show ys = xs from hr)
    simp only [row,adjust_eq x b h]
    split
    · exact Adjacency.build_ok _
    · rfl

def credit (xs : List (Vertex n)) (x : Vertex n) := xs.idxOf x - 10

theorem assign_distinct {xs : List (Vertex n)} (h : xs.Nodup) (x : Vertex n) (b : Bool) :
    (Adjacency.assign x b xs).Nodup := by
  simp only [Adjacency.assign]
  split
  · split
    · exact h
    · exact List.nodup_cons.mpr ⟨by assumption,h⟩
  · exact h.filter _

theorem amortized {xs : List (Vertex n)} (h : xs.Nodup) (x : Vertex n) (b : Bool) (c : Nat)
    (buy : price n ≤ c+credit xs x) :
    let old := Adjacency.assign x b xs
    (row x b c (.repeated xs)).1 = Adjacency.build old ∧
      3*n+4+9*old.length ≤ c+credit xs x := by
  have nd := assign_distinct h x b
  have le : (Adjacency.assign x b xs).length ≤ n := by simpa using nd.length_le_card
  have depth : (adjust x b xs).2 = xs.idxOf x := (find_spec x b xs).2.2
  unfold credit at *
  simp only [row,adjust_eq x b h,depth,ite_eq_left buy]
  unfold price at buy
  exact ⟨trivial,by omega⟩

theorem preserve {g : Rows n} (h : DistinctRows g) (a : Edit n) :
    DistinctRows (install g a) := by
  intro i
  simp only [Reach.install,lookup_write]
  split
  · exact assign_distinct (h _) _ _
  · exact h _

theorem built_indexed (xs : List (Vertex n)) (h : xs.Nodup) :
    ∃ d, Adjacency.build xs = .indexed d := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨out,ok⟩ := List.nodup_cons.mp h
    obtain ⟨d,e⟩ := ih ok
    have a := Adjacency.build_ok xs
    rw [e] at a
    have t : d.Shows xs := a
    simp [Adjacency.build,e,t.mem,out]

theorem converted {xs : List (Vertex n)} (h : xs.Nodup) (x : Vertex n) (b : Bool) (c : Nat) :
    (∃ d, (row x b c (.repeated xs)).1 = .indexed d) ↔ price n ≤ c+credit xs x := by
  have depth : (adjust x b xs).2 = xs.idxOf x := (find_spec x b xs).2.2
  constructor
  · intro ⟨d,e⟩
    by_contra no
    unfold credit at no
    simp [row,depth,no] at e
  · intro buy
    rw [(amortized h x b c buy).1]
    exact built_indexed _ (assign_distinct h x b)

structure Side (n : Nat) where
  rows : IndexedRows n
  budget : Store n Nat

def Side.Funded (s : Side n) := ∀ i,
  (∃ d, lookup s.rows i = .indexed d) ↔ price n ≤ lookup s.budget i

def Side.Agrees (s : Side n) (g : Rows n) :=
  IndexedRows.Represents s.rows g ∧ DistinctRows g ∧ s.Funded

def Side.start (g : Rows n) : Side n := ⟨g.map .repeated,Vector.replicate n 0⟩

theorem Side.start_ok {g : Rows n} (h : DistinctRows g) : (Side.start g).Agrees g := by
  refine ⟨fun i => ?_,h,fun i => ?_⟩
  · simp [Side.start,lookup,Adjacency.Represents]
  · simp [Side.start,lookup,price]

def Side.act (s : Side n) (a : Edit n) : Side n :=
  let c := lookup s.budget a.src
  let z := row a.dst a.present c (lookup s.rows a.src)
  ⟨write s.rows a.src z.1,write s.budget a.src z.2⟩

theorem Side.Agrees.act {s : Side n} {g : Rows n} (h : s.Agrees g) (a : Edit n) :
    (s.act a).Agrees (install g a) := by
  refine ⟨fun i => ?_,preserve h.2.1 a,fun i => ?_⟩
  · simp only [Side.act,Reach.install,lookup_write]
    split
    · exact row_ok a.dst a.present _ (h.1 _) (h.2.1 _)
    · exact h.1 _
  · simp only [Side.act,lookup_write]
    split
    · have ok := h.1 a.src
      have paid := h.2.2 a.src
      cases e : lookup s.rows a.src with
      | repeated xs =>
        rw [e] at ok
        have nd : xs.Nodup := (show xs = lookup g a.src from ok).symm ▸ h.2.1 _
        have k := (find_spec a.dst a.present xs).2.2
        exact (converted nd a.dst a.present _).trans (by simp [row,adjust,k,credit])
      | indexed d =>
        rw [e] at paid
        have got := paid.mp ⟨d,rfl⟩
        cases a.present <;> simp [row,Adjacency.update,got] <;> split <;> simp
    · exact h.2.2 _

structure State (n : Nat) where
  tree : Linked n
  temp : Template n
  out : Side n
  back : Side n

def Agrees (s : State n) (d : Directory n) :=
  s.tree = d.tree ∧ s.temp = d.temp ∧ s.out.Agrees d.rows ∧ s.back.Agrees d.back

def next (s : State n) (a : Edit n) : State n :=
  let f := s.out.act a
  let r := s.back.act (flipEdge a)
  ⟨IndexedRows.advance s.tree s.temp f.rows r.rows a,s.temp,f,r⟩

theorem next_ok {s : State n} {d : Directory n} (h : Agrees s d) (a : Edit n) :
    Agrees (next s a) (d.next a) := by
  have f := h.2.2.1.act a
  have r := h.2.2.2.act (flipEdge a)
  refine ⟨?_,h.2.1,f,r⟩
  simp only [next,Directory.next,h.1,h.2.1,IndexedRows.advance_eq f.1 r.1]

def promote (d : Directory n) : State n :=
  ⟨d.tree,d.temp,.start d.rows,.start d.back⟩

theorem promote_ok (d : Directory n) (gs : DistinctRows d.rows) (rs : DistinctRows d.back) :
    Agrees (promote d) d :=
  ⟨rfl,rfl,Side.start_ok gs,Side.start_ok rs⟩

theorem advance {s : State n} {d : Directory n} (h : Agrees s d) (a : Vertex n)
    (ps : List (Edit n)) :
    Agrees (ps.foldl next s) ((linked a).replay d ps) := by
  induction ps generalizing s d with
  | nil => exact h
  | cons x ps ih => exact ih (next_ok h x)

theorem history (a : Vertex n) (g : Rows n) (hg : DistinctRows g) (hr : DistinctRows (incomingRows g))
    (ps : List (Edit n)) :
    let d := (linked a).init g
    let z := ps.foldl next (promote d)
    z.tree.seen = answer a (ps.foldl install g) ∧ Agrees z ((linked a).replay d ps) := by
  have h := advance (promote_ok ((linked a).init g) hg hr) a ps
  exact ⟨(congrArg Linked.seen h.1).trans (linked_history a g ps),h⟩

end Promotion
end Incremental.Reach

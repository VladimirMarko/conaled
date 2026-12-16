import Applications.Incremental.Reach.Promotion
import Applications.Incremental.Reach.SwitchCost

/-! Reverse a row promotion without disturbing discovery order. -/
set_option autoImplicit false
set_option warningAsError true

namespace Incremental.Reach.Turn

open Dijkstra.Store Siblings
variable {n : Nat}

def skipCount (q : Pointers n) (x : Vertex n) : Nat → Option (Vertex n) → Nat
  | 0,_ | _+1,none => 0
  | k+1,some i => if i == x then 0 else skipCount q x k (lookup q i) + 1

theorem skipped {p q : Pointers n} {xs : List (Vertex n)} {b : Option (Vertex n)}
    (h : Chain p q b xs) (x : Vertex n) (k : Nat) :
    skipCount q x k xs.head? = min k (xs.idxOf x) := by
  induction xs generalizing b k with
  | nil => cases k <;> simp [skipCount]
  | cons i xs ih =>
    cases k with
    | zero => simp [skipCount]
    | succ k =>
      simp only [Chain] at h
      by_cases e : i = x
      · subst i; simp [skipCount]
      · simp [skipCount,h.2.1,ih h.2.2 k,e]

def prices (add hit : Bool) (depth : Nat) : Bill := fun indexed =>
  if indexed then 2 + if hit == add then 0 else 8
  else 1 + if add then depth+1 else if hit then 2*depth+1 else depth

/-- Enough skips to exhaust any saving on the list side. -/
def limit (add hit : Bool) : Nat :=
  if add then (if hit then 0 else 8) else if hit then 4 else 1

theorem capped (add hit : Bool) (k : Nat) :
    loss (prices add hit (min (limit add hit) k)) true = loss (prices add hit k) true := by
  cases add <;> cases hit <;> simp [loss,prices,limit] <;> omega

def restore (d : Neighbors n) : List (Vertex n) :=
  let rec collect : Nat → Option (Vertex n) → List (Vertex n)
    | 0,_ | _+1,none => []
    | k+1,some i => i :: collect k (lookup d.next i)
  collect n d.head

theorem restore_eq {d : Neighbors n} {xs : List (Vertex n)} (h : d.Shows xs) :
    restore d = xs := by
  have aux {ys : List (Vertex n)} {b : Option (Vertex n)} (hc : Chain d.prev d.next b ys)
      {k : Nat} (le : ys.length ≤ k) : restore.collect d k ys.head? = ys := by
    induction ys generalizing k b with
    | nil => cases k <;> rfl
    | cons i ys ih =>
      cases k with
      | zero => simp at le
      | succ k =>
        simp only [Chain] at hc
        simp [restore.collect,hc.2.1,ih hc.2.2 (show ys.length ≤ k by simpa using le)]
  rw [restore,h.head]
  exact aux h.chain (by simpa using h.nodup.length_le_card)

def change (x : Vertex n) (add : Bool) (r : Adjacency n) : Adjacency n × Nat :=
  match r with
  | .repeated xs =>
    let z := Promotion.find x add xs
    let ys := if add && !z.found then x::xs else z.row
    (.repeated ys,loss (prices add z.found z.depth) false)
  | .indexed d =>
    let hit := lookup d.member x
    let k := skipCount d.next x (limit add hit) d.head
    (Adjacency.update x add r,loss (prices add hit k) true)

def mode : Adjacency n → Bool
  | .indexed _ => true
  | .repeated _ => false

theorem change_ok {r : Adjacency n} {xs : List (Vertex n)}
    (h : r.Represents xs) (nd : xs.Nodup) (x : Vertex n) (add : Bool) :
    let z := change x add r
    z.1.Represents (Adjacency.assign x add xs) ∧ mode z.1 = mode r ∧
      z.2 = loss (prices add (decide (x ∈ xs)) (xs.idxOf x)) (mode r) := by
  cases r with
  | repeated ys =>
    cases (show ys = xs from h)
    have spec := Promotion.find_spec x add xs
    have eq : (Promotion.find x add xs).found = decide (x ∈ xs) := by rw [Bool.eq_iff_iff]; simp [spec.1]
    exact ⟨Promotion.adjust_eq x add nd,rfl,by simp [change,mode,eq,spec.2.2]⟩
  | indexed d =>
    have s : d.Shows xs := h
    have eq : lookup d.member x = decide (x ∈ xs) := by rw [Bool.eq_iff_iff]; simp [s.mem]
    refine ⟨Adjacency.update_ok h x add,?_,?_⟩
    · cases add <;> cases e : lookup d.member x <;> simp [change,Adjacency.update,mode,e]
    · simp [change,mode,eq,s.head,skipped s.chain,capped]

def swap : Adjacency n → Adjacency n
  | .indexed d => .repeated (restore d)
  | .repeated xs => Adjacency.build xs

theorem swap_ok {r : Adjacency n} {xs : List (Vertex n)}
    (h : r.Represents xs) (nd : xs.Nodup) :
    (swap r).Represents xs ∧ mode (swap r) = !mode r := by
  cases r with
  | repeated ys =>
    cases (show ys = xs from h)
    obtain ⟨d,e⟩ := Promotion.built_indexed xs nd
    exact ⟨Adjacency.build_ok xs,by rw [swap,e]; rfl⟩
  | indexed d => exact ⟨restore_eq h,rfl⟩

def settle (s : Nat) (r : Adjacency n) (k : Nat) : Adjacency n × Nat :=
  if Promotion.price n ≤ s+k then (swap r,0) else (r,s+k)

theorem settle_ok {r : Adjacency n} {xs : List (Vertex n)}
    (h : r.Represents xs) (nd : xs.Nodup) (s k : Nat) :
    let z := settle s r k
    z.1.Represents xs ∧
      Meter.mk (mode z.1) z.2 = (Meter.mk (mode r) s).tick (Promotion.price n) k := by
  obtain ⟨rep,m⟩ := swap_ok h nd
  simp only [settle,Meter.tick]
  split
  · exact ⟨rep,by rw [m]⟩
  · exact ⟨h,rfl⟩

theorem price_bound {xs : List (Vertex n)} (h : xs.Nodup) (x : Vertex n) (add i : Bool) :
    loss (prices add (decide (x ∈ xs)) (xs.idxOf x)) i ≤ Promotion.price n := by
  have e : xs.length ≤ n := by simpa using h.length_le_card
  have f : xs.idxOf x ≤ xs.length := List.idxOf_le_length
  have pos := x.isLt
  by_cases hit : x ∈ xs <;> cases add <;> cases i <;>
    simp [loss,prices,hit,Promotion.price] <;> omega

def event (i : Bool) (k : Nat) := if i then k+2 else 1

inductive Event (n : Nat) where
  | edit (x : Vertex n) (add : Bool)
  | read

def Event.bill (xs : List (Vertex n)) : Event n → Bill
  | .edit x b => prices b (decide (x ∈ xs)) (xs.idxOf x)
  | .read => fun i => event i xs.length

def Event.apply (xs : List (Vertex n)) : Event n → List (Vertex n)
  | .edit x b => Adjacency.assign x b xs
  | .read => xs

def traffic (xs : List (Vertex n)) : List (Event n) → List Bill
  | [] => []
  | a::as => a.bill xs :: traffic (a.apply xs) as

theorem distinct {xs : List (Vertex n)} (h : xs.Nodup) (a : Event n) :
    (a.apply xs).Nodup := by
  cases a with
  | edit x b => exact Promotion.assign_distinct h x b
  | read => exact h

theorem bounded {xs : List (Vertex n)} (h : xs.Nodup) (as : List (Event n)) :
    ∀ p ∈ traffic xs as, ∀ b, loss p b ≤ Promotion.price n := by
  induction as generalizing xs with
  | nil => simp [traffic]
  | cons a as ih =>
    intro p hp i
    rw [traffic,List.mem_cons] at hp
    rcases hp with rfl|e
    · cases a with
      | edit x b => exact price_bound h x b i
      | read =>
        have k : xs.length ≤ n := by simpa using h.length_le_card
        cases i <;> simp [Event.bill,event,loss,Promotion.price]
        omega
    · exact ih (distinct h a) _ e i

structure Row (n : Nat) where
  data : Adjacency n
  spent : Nat

def Row.meter (r : Row n) : Meter := ⟨mode r.data,r.spent⟩

def sample (d : Adjacency n) : Event n → Adjacency n × Nat
  | .edit x b => change x b d
  | .read => (d,match d with | .indexed z => (restore z).length+1 | .repeated _ => 0)

def Row.act (r : Row n) (a : Event n) : Row n :=
  let p := sample r.data a
  let z := settle r.spent p.1 p.2
  ⟨z.1,z.2⟩

theorem sample_ok {r : Adjacency n} {xs : List (Vertex n)}
    (h : r.Represents xs) (nd : xs.Nodup) (a : Event n) :
    let z := sample r a
    z.1.Represents (a.apply xs) ∧ mode z.1 = mode r ∧ z.2 = loss (a.bill xs) (mode r) := by
  cases a with
  | edit x b => exact change_ok h nd x b
  | read =>
    refine ⟨h,rfl,?_⟩
    cases r with
    | repeated ys => simp [sample,loss,mode,Event.bill,event]
    | indexed d =>
      simp [sample,restore_eq (show d.Shows xs from h),loss,mode,Event.bill,event]

theorem act_ok {r : Row n} {xs : List (Vertex n)}
    (h : r.data.Represents xs) (nd : xs.Nodup) (a : Event n) :
    (r.act a).data.Represents (a.apply xs) ∧
    (r.act a).meter = r.meter.tick (Promotion.price n) (loss (a.bill xs) r.meter.indexed) := by
  obtain ⟨rep,m,t⟩ := sample_ok h nd a
  obtain ⟨he,me⟩ := settle_ok rep (distinct nd a) r.spent (sample r.data a).2
  rw [m] at me
  refine ⟨he,?_⟩
  change _ = r.meter.tick _ (loss (a.bill xs) (mode r.data))
  rw [← t]
  exact me

/-- Excess over the sum of the cheaper individual services, including flat conversions. -/
def actual (r : Row n) (xs : List (Vertex n)) : List (Event n) → Nat
  | [] => 0
  | a::as =>
    let y := r.act a
    loss (a.bill xs) r.meter.indexed + move (Promotion.price n) r.meter.indexed y.meter.indexed +
      actual y (a.apply xs) as

theorem actual_eq {r : Row n} {xs : List (Vertex n)}
    (h : r.data.Represents xs) (nd : xs.Nodup) (as : List (Event n)) :
    actual r xs as = charge (Promotion.price n) r.meter (traffic xs as) := by
  induction as generalizing r xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨rep,m⟩ := act_ok h nd a
    rw [actual,traffic,charge,ih rep (distinct nd a),m]

theorem reversible {xs : List (Vertex n)} (nd : xs.Nodup) (as : List (Event n)) :
    actual ⟨.repeated xs,0⟩ xs as ≤ 5 * optimum (Promotion.price n) (traffic xs as) := by
  rw [actual_eq (by rfl) nd]
  exact bound _ (by unfold Promotion.price; omega) _ (bounded nd as)

structure Side (n : Nat) where
  rows : IndexedRows n
  budget : Store n Nat

def Side.Agrees (s : Side n) (g : Rows n) :=
  IndexedRows.Represents s.rows g ∧ DistinctRows g

def Side.start (g : Rows n) : Side n := ⟨g.map .repeated,Vector.replicate n 0⟩

theorem Side.start_ok {g : Rows n} (h : DistinctRows g) : (Side.start g).Agrees g := by
  exact ⟨fun i => by simp [Side.start,lookup,Adjacency.Represents],h⟩

def Side.push (s : Side n) (i : Vertex n) (a : Event n) : Side n :=
  let z := (Row.mk (lookup s.rows i) (lookup s.budget i)).act a
  ⟨write s.rows i z.data,write s.budget i z.spent⟩

def Side.act (s : Side n) (a : Edit n) : Side n :=
  s.push a.src (.edit a.dst a.present)

theorem Side.Agrees.act {s : Side n} {g : Rows n} (h : s.Agrees g) (a : Edit n) :
    (s.act a).Agrees (install g a) := by
  refine ⟨fun i => ?_,Promotion.preserve h.2 a⟩
  simp only [Side.act,Side.push,Reach.install,lookup_write]
  split
  · exact (act_ok (r := ⟨_,_⟩) (h.1 _) (h.2 _) (.edit a.dst a.present)).1
  · exact h.1 _

def Side.visit (s : Side n) (i : Vertex n) := s.push i .read

theorem Side.Agrees.visit {s : Side n} {g : Rows n} (h : s.Agrees g) (i : Vertex n) :
    (s.visit i).Agrees g := by
  refine ⟨fun j => ?_,h.2⟩
  simp only [Side.visit,Side.push,lookup_write]
  split
  · subst j; exact (act_ok (r := ⟨_,_⟩) (h.1 _) (h.2 _) .read).1
  · exact h.1 _

theorem Side.Agrees.visits {s : Side n} {g : Rows n} (h : s.Agrees g) (xs : List (Vertex n)) :
    (xs.foldl Side.visit s).Agrees g := by
  exact List.foldlRecOn (motive := fun t => Side.Agrees t g) xs Side.visit h
    (fun _ valid i _ => valid.visit i)

structure State (n : Nat) where
  tree : Linked n
  temp : Template n
  out : Side n
  back : Side n

/-- The lists report traversals after the edge edit. They may be arbitrary for correctness. -/
structure Request (n : Nat) where
  edge : Edit n
  forward : List (Vertex n)
  reverse : List (Vertex n)

def Agrees (s : State n) (d : Directory n) :=
  s.tree = d.tree ∧ s.temp = d.temp ∧ s.out.Agrees d.rows ∧ s.back.Agrees d.back

def next (s : State n) (a : Request n) : State n :=
  let f := s.out.act a.edge
  let r := s.back.act (flipEdge a.edge)
  ⟨IndexedRows.advance s.tree s.temp f.rows r.rows a.edge,s.temp,
    a.forward.foldl Side.visit f,a.reverse.foldl Side.visit r⟩

theorem next_ok {s : State n} {d : Directory n} (h : Agrees s d) (a : Request n) :
    Agrees (next s a) (d.next a.edge) := by
  have f := h.2.2.1.act a.edge
  have r := h.2.2.2.act (flipEdge a.edge)
  refine ⟨?_,h.2.1,f.visits _,r.visits _⟩
  simp only [next,Directory.next,h.1,h.2.1,IndexedRows.advance_eq f.1 r.1]

def init (d : Directory n) : State n :=
  ⟨d.tree,d.temp,.start d.rows,.start d.back⟩

theorem advance {s : State n} {d : Directory n} (h : Agrees s d) (a : Vertex n)
    (ps : List (Request n)) :
    Agrees (ps.foldl next s) ((linked a).replay d (ps.map Request.edge)) := by
  induction ps generalizing s d with
  | nil => exact h
  | cons x ps ih => exact ih (next_ok h x)

theorem history (a : Vertex n) (g : Rows n) (hg : DistinctRows g) (hr : DistinctRows (incomingRows g))
    (ps : List (Request n)) :
    let z := ps.foldl next (init ((linked a).init g))
    z.tree.seen = answer a ((ps.map Request.edge).foldl install g) ∧
      Agrees z ((linked a).replay ((linked a).init g) (ps.map Request.edge)) := by
  let d := (linked a).init g
  have ok : Agrees (init d) d := ⟨rfl,rfl,Side.start_ok hg,Side.start_ok hr⟩
  have h := advance ok a ps
  exact ⟨(congrArg Linked.seen h.1).trans (linked_history a g _),h⟩

end Incremental.Reach.Turn

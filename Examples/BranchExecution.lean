import SquareKit.PartialLoop

/-! A binary fold compiled to postfix control or evaluated with exact subtree
memoization. A pending instruction suffix and an operand tail may both be live. -/
namespace Examples.BranchExecution
open PartialLoop

inductive Tree where
  | leaf (n : Nat)
  | fork (l r : Tree)
  deriving DecidableEq, Repr

abbrev Algebra := Nat → Nat → Nat

def value (op : Algebra) : Tree → Nat
  | .leaf n => n
  | .fork l r => op (value op l) (value op r)

def nodes : Tree → Nat
  | .leaf _ => 1
  | .fork l r => nodes l + nodes r + 1

def depth : Tree → Nat
  | .leaf _ => 1
  | .fork l r => max (depth l) (depth r) + 1

inductive Instr where
  | push (n : Nat)
  | join
  deriving DecidableEq, Repr

def emit : Tree → List Instr → List Instr
  | .leaf n, k => .push n :: k
  | .fork l r, k => emit l (emit r (.join :: k))

theorem length (t : Tree) (k : List Instr) :
    (emit t k).length = nodes t + k.length := by
  induction t generalizing k <;> simp [emit, nodes, *] <;> omega

abbrev Registers := List Instr × List Nat

def reducePair {K : Type} (op : Algebra) : K × List Nat → K × List Nat
  | (k,r::l::tail) => (k,op l r::tail)
  | (k,_) => (k,[])

def machine (op : Algebra) : Body Registers (List Nat) Registers :=
  .branch (fun (pc,vs) => match pc with
    | [] => Sum.inl vs
    | i::is => Sum.inr (i,is,vs))
    (.done id)
    (.branch (fun (i,is,vs) => match i with
      | .push n => Sum.inl (is,n::vs)
      | .join => Sum.inr (is,vs))
      (.jump id)
      (.jump (reducePair op)))

theorem append_run {S A : Type} (b : Body S A S) (m n : Nat) (x : A ⊕ S) :
    run b (m+n) x = run b n (run b m x) := by
  rw [Nat.add_comm, run, run, run, Function.iterate_add_apply]

/-- All subsequent instructions and lower operands survive the subtree. -/
theorem stack (op : Algebra) (t : Tree) (k : List Instr) (vs : List Nat) :
    run (machine op) (nodes t) (.inr (emit t k,vs)) =
      .inr (k,value op t :: vs) := by
  induction t generalizing k vs with
  | leaf => rfl
  | fork l r hl hr =>
    rw [nodes, emit, append_run, append_run, hl, hr]
    rfl

theorem returns (op : Algebra) (t : Tree) :
    run (machine op) (nodes t + 1) (.inr (emit t [],[])) = .inl [value op t] := by
  rw [append_run, stack]
  rfl

theorem selected (op : Algebra) (t : Tree) :
    [value op t] ∈ SelectedFixedPoint.solution (operator (denote (machine op))) (emit t [],[]) :=
  (adequate _ _ _).mpr ⟨_,returns op t⟩

/-- Peak operand slots above the inherited tail during postfix evaluation. -/
def slots : Tree → Nat
  | .leaf _ => 1
  | .fork l r => max (slots l) (1 + slots r)

abbrev Cache := List (Tree × Nat)
def Valid (op : Algebra) (c : Cache) := ∀ t v, (t,v) ∈ c → v = value op t

def lookup (t : Tree) : Cache → Option Nat × Nat
  | [] => (none,0)
  | (u,v)::c => if t = u then (some v,1) else
      let (r,n) := lookup t c
      (r,n+1)

theorem hit {t : Tree} {c : Cache} {v : Nat} (h : (lookup t c).1 = some v) :
    (t,v) ∈ c := by
  induction c with
  | nil => cases h
  | cons p c ih =>
    obtain ⟨u,w⟩ := p
    by_cases e : t = u
    · subst u
      simp [lookup] at h
      subst w
      simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookup,e] using h))

theorem store {op : Algebra} {c : Cache} (h : Valid op c) (t : Tree) :
    Valid op ((t,value op t)::c) := by
  intro u v e
  rcases List.mem_cons.mp e with e|e
  · cases e; rfl
  · exact h _ _ e

structure Result where
  answer : Nat
  cache : Cache
  calls : Nat
  probes : Nat

def memo (op : Algebra) (t : Tree) (c : Cache) : Result :=
  let (found,n) := lookup t c
  match found with
  | some v => ⟨v,c,1,n⟩
  | none => match t with
    | .leaf v => ⟨v,(t,v)::c,1,n⟩
    | .fork l r =>
      let a := memo op l c
      let b := memo op r a.cache
      let v := op a.answer b.answer
      ⟨v,(t,v)::b.cache,a.calls+b.calls+1,n+a.probes+b.probes⟩

theorem memo_correct (op : Algebra) (t : Tree) (c : Cache) (h : Valid op c) :
    (memo op t c).answer = value op t ∧ Valid op (memo op t c).cache := by
  induction t generalizing c with
  | leaf v =>
    rw [memo]
    cases e : lookup (.leaf v) c with
    | mk f n =>
      cases f with
      | none => exact ⟨rfl,store h _⟩
      | some x => exact ⟨h _ _ (hit (by rw [e])),h⟩
  | fork l r hl hr =>
    rw [memo]
    cases e : lookup (.fork l r) c with
    | mk f n =>
      cases f with
      | some x => exact ⟨h _ _ (hit (by rw [e])),h⟩
      | none =>
        obtain ⟨a,ha⟩ := hl c h
        obtain ⟨b,hb⟩ := hr _ ha
        simp only [a,b]
        exact ⟨rfl,store hb _⟩

def digit (x y : Nat) := 10*x+y
def pair := Tree.fork (.leaf 1) (.leaf 2)
def repeated := Tree.fork pair pair

example : value digit pair = 12 ∧ value digit (.fork (.leaf 2) (.leaf 1)) = 21 := by decide
example : nodes repeated = 7 ∧ depth repeated = 3 ∧ slots repeated = 3 := by decide
example : let m := memo digit repeated []
          (m.answer,m.calls,m.probes,m.cache.length) = (132,5,2,4) := by decide
example : (memo digit pair [(pair,21)]).answer ≠ value digit pair := by decide

/-- Count operands in the same postfix order, with an arbitrary incoming
height. A malformed join uses truncated subtraction. -/
def peak : List Instr → Nat → Nat
  | [], h => h
  | .push _::is, h => max h (peak is (h+1))
  | .join::is, h => max h (peak is (h-1))

theorem peak_start (k : List Instr) (h : Nat) : h ≤ peak k h := by
  rcases k with _|⟨_|_,_⟩
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_max_left _ _

theorem peak_emit (t : Tree) (k : List Instr) (h : Nat) :
    peak (emit t k) h = max (h + slots t) (peak k (h+1)) := by
  induction t generalizing h k with
  | leaf =>
    have bound := peak_start k (h+1)
    rw [emit,peak,slots,max_eq_right (le_trans (Nat.le_succ h) bound),max_eq_right bound]
  | fork l r hl hr =>
    have pos : 0 < slots r := by cases r <;> rw [slots] <;> omega
    rw [emit,hl,hr,peak,slots, Nat.add_sub_cancel]
    omega

theorem memo_stack (op : Algebra) (t : Tree) (c : Cache) (h : Valid op c) :
    run (machine op) (nodes t + 1) (.inr (emit t [],[])) =
      .inl [(memo op t c).answer] := by
  rw [(memo_correct op t c h).1, returns]

/-- When the tree is a run-time input, retain unvisited subtrees and join
markers instead of emitting a program as large as the tree. -/
abbrev Pending := List (Option Tree) × List Nat

def dynamic (op : Algebra) : Body Pending (List Nat) Pending :=
  .branch (fun (todo,vs) => match todo with
    | [] => Sum.inl vs
    | item::k => Sum.inr (item,k,vs))
    (.done id)
    (.branch (fun (item,k,vs) => match item with
      | some t => Sum.inl (t,k,vs)
      | none => Sum.inr (k,vs))
      (.branch (fun (t,k,vs) => match t with
        | .leaf v => Sum.inl (k,v::vs)
        | .fork l r => Sum.inr (some l::some r::none::k,vs))
        (.jump id) (.jump id))
      (.jump (reducePair op)))

def visits : Tree → Nat
  | .leaf _ => 1
  | .fork l r => 1 + visits l + visits r + 1

theorem pending (op : Algebra) (t : Tree) (k : List (Option Tree)) (vs : List Nat) :
    run (dynamic op) (visits t) (.inr (some t::k,vs)) =
      .inr (k,value op t::vs) := by
  induction t generalizing k vs with
  | leaf => rfl
  | fork l r hl hr =>
    rw [visits, append_run, append_run, append_run]
    change run _ 1 (run _ (visits r) (run _ (visits l)
      (.inr (some l::some r::none::k,vs)))) = _
    rw [hl,hr]
    rfl

theorem dynamic_returns (op : Algebra) (t : Tree) :
    run (dynamic op) (visits t + 1) (.inr ([some t],[])) = .inl [value op t] := by
  rw [append_run, pending]
  rfl

example :
    visits repeated = 10 ∧
    run (dynamic digit) 2 (.inr ([some repeated],[])) =
      .inr ([some (.leaf 1),some (.leaf 2),none,some pair,none],[]) := ⟨rfl,rfl⟩

theorem repeated_peak : peak (emit repeated []) 0 = 3 := by
  rw [peak_emit]
  rfl

theorem warm_pair :
    run (machine digit) 8 (.inr (emit repeated [],[])) =
      .inl [(memo digit repeated [(pair,12)]).answer] := by
  have valid : Valid digit [(pair,12)] := store (op := digit) (c := []) (by simp [Valid]) pair
  exact memo_stack digit repeated _ valid

end Examples.BranchExecution

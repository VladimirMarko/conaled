import Examples.BranchExecution
import Applications.Incremental.Stateful

/-! Repair a compiled binary fold after replacing a subtree. Paths past a leaf
are ignored. A replacement by a leaf deletes the previous descendants. -/
namespace Examples.BranchRepair
open BranchExecution Incremental PartialLoop

abbrev Edit := List Bool × Tree

def replace (u : Tree) : List Bool → Tree → Tree
  | [], _ => u
  | _::_, .leaf v => .leaf v
  | false::ds, .fork l r => .fork (replace u ds l) r
  | true::ds, .fork l r => .fork l (replace u ds r)

inductive Saved where
  | tip (v : Nat)
  | node (v : Nat) (l r : Saved)
  deriving Repr

def read : Saved → Nat
  | .tip v | .node v _ _ => v

def cells : Saved → Nat
  | .tip _ => 1
  | .node _ l r => cells l + cells r + 1

def join (op : Algebra) (l r : Saved) := Saved.node (op (read l) (read r)) l r

/-- Count one creation per new cached node, including every changed ancestor. -/
abbrev Build := Saved × Nat

def combine (op : Algebra) (a b : Build) : Build :=
  (join op a.1 b.1,a.2+b.2+1)

def init (op : Algebra) : Tree → Build
  | .leaf v => (.tip v,1)
  | .fork l r => combine op (init op l) (init op r)

def repair (op : Algebra) (u : Tree) : List Bool → Saved → Build
  | [], _ => init op u
  | _::_, s@(.tip _) => (s,0)
  | false::ds, .node _ l r => combine op (repair op u ds l) (r,0)
  | true::ds, .node _ l r => combine op (l,0) (repair op u ds r)

theorem initialized (op : Algebra) (t : Tree) :
    read (init op t).1 = value op t ∧ (init op t).2 = nodes t ∧
      cells (init op t).1 = nodes t := by
  induction t with
  | leaf => exact ⟨rfl,rfl,rfl⟩
  | fork l r hl hr =>
    refine ⟨congrArg₂ op hl.1 hr.1, ?_, ?_⟩ <;>
      simp [init, combine, join, cells, nodes, hl.2.1, hl.2.2, hr.2.1, hr.2.2]

theorem repaired (op : Algebra) (u : Tree) (ds : List Bool) (t : Tree) :
    (repair op u ds (init op t).1).1 = (init op (replace u ds t)).1 ∧
    (repair op u ds (init op t).1).2 ≤ nodes (replace u ds t) := by
  induction ds generalizing t with
  | nil => exact ⟨rfl,(initialized op u).2.1.le⟩
  | cons d ds ih =>
    cases t with
    | leaf => exact ⟨rfl,Nat.zero_le _⟩
    | fork l r =>
      have hl := ih l
      have hr := ih r
      cases d <;> simp [init, combine, join, replace, repair, nodes, hl.1, hr.1] <;> omega

def trees : ChangeObj := ⟨Tree,Edit,fun t e => replace e.2 e.1 t⟩
def answers : ChangeObj := ⟨Nat,Nat,fun _ v => v⟩

def ops (op : Algebra) : Stateful.Ops trees answers where
  State := Saved
  init t := (init op t).1
  repair s e :=
    let w := (repair op e.2 e.1 s).1
    (w,read w)
  observe := read

theorem laws (op : Algebra) :
    Stateful.Laws (value op) (ops op) (fun t s => s = (init op t).1) where
  init _ := rfl
  repair t s e h := by subst s; exact (repaired op e.2 e.1 t).1
  observe t s h := by subst s; exact (initialized op t).1
  boundary _ _ _ _ := rfl

def current (t : Tree) (es : List Edit) :=
  es.foldl (fun x e => replace e.2 e.1 x) t

def maintain (op : Algebra) (t : Tree) (es : List Edit) :=
  es.foldl (fun b e =>
    let r := repair op e.2 e.1 b.1
    (r.1,b.2+r.2)) (init op t)

def rebuild : Tree → List Edit → Nat
  | t, [] => nodes t
  | t, e::es => nodes t + rebuild (replace e.2 e.1 t) es

theorem history (op : Algebra) (t : Tree) (es : List Edit) :
    (maintain op t es).1 = (init op (current t es)).1 ∧
    (maintain op t es).2 ≤ rebuild t es := by
  suffices h : ∀ (x : Tree) (n : Nat),
      let w := es.foldl (fun (b : Build) (e : Edit) =>
        let r := repair op e.2 e.1 b.1
        (r.1,b.2+r.2)) ((init op x).1,n)
      w.1 = (init op (current x es)).1 ∧ w.2 + nodes x ≤ n + rebuild x es by
    have a := h t (init op t).2
    change (maintain op t es).1 = _ ∧ (maintain op t es).2 + nodes t ≤
      (init op t).2 + rebuild t es at a
    rw [(initialized op t).2.1] at a
    exact ⟨a.1,by omega⟩
  clear t
  induction es with
  | nil => intro x n; exact ⟨rfl,le_rfl⟩
  | cons e es ih =>
    intro x n
    obtain ⟨eq,le⟩ := repaired op e.2 e.1 x
    simp only [List.foldl_cons, eq, rebuild]
    have a := ih (replace e.2 e.1 x) (n+(repair op e.2 e.1 (init op x).1).2)
    exact ⟨a.1, by dsimp only at a; omega⟩

theorem fresh (op : Algebra) (t : Tree) (es : List Edit) :
    let x := current t es
    let s := (maintain op t es).1
    run (machine op) (nodes x+1) (.inr (emit x [],[])) = .inl [read s] ∧
    [read s] ∈ SelectedFixedPoint.solution (operator (denote (machine op))) (emit x [],[]) ∧
    run (dynamic op) (visits x+1) (.inr ([some x],[])) = .inl [read s] ∧
    cells s = nodes x := by
  dsimp only
  rw [(history op t es).1, (initialized op _).1]
  exact ⟨returns _ _,selected _ _,dynamic_returns _ _,(initialized op _).2.2⟩

def edits : List Edit :=
  [([false,false],.leaf 3), ([true],.leaf 0), ([true,false],.leaf 9), ([true],pair)]

example : read (init digit repeated).1 = 132 ∧
    read (maintain digit repeated (edits.take 1)).1 = 332 := by decide

example : (maintain digit repeated edits).2 = 17 ∧ rebuild repeated edits = 31 ∧
    cells (maintain digit repeated edits).1 = 7 := by decide

/-- The replacement change at the public boundary carries the new root. -/
theorem delete_change :
    ((ops digit).repair ((ops digit).init repeated) ([true],Tree.leaf 0)).2 = (120 : Nat) := by
  have h := laws digit
  exact (h.boundary repeated _ ([true],Tree.leaf 0) (h.init repeated)).trans
    (h.observe _ _ (h.repair repeated _ ([true],Tree.leaf 0) (h.init repeated)))

theorem after_deletion :
    let x := current repeated (edits.take 2)
    run (machine digit) 6 (.inr (emit x [],[])) = .inl [320] ∧
    run (dynamic digit) 8 (.inr ([some x],[])) = .inl [320] := by
  have h := fresh digit repeated (edits.take 2)
  exact ⟨h.1,h.2.2.1⟩

end Examples.BranchRepair

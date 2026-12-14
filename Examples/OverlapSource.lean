import Examples.OverlapGrid
import Examples.CheckedSource

/-! Expand only a group declaration. Require the existing comparison
reader to resolve each resulting edge against both named carriers. -/
namespace SquareKit.FiniteTheory.Comparison.Overlap

structure Block where
  name : String
  left : String
  right : String
  xs : List (List String)
  ys : List (List String)

def Block.groups (b : Block) : Groups String b.xs.length b.ys.length :=
  ⟨b.xs.get,b.ys.get⟩

def Block.row (b : Block) : Row :=
  ["relate", b.name, b.left, b.right] ++ b.groups.grid.map toString

def labels (s : String) : Except String (List String) := do
  if s = "-" then return []
  let names := NamedChoices.parts s
  for name in names do
    if let .error _ := NamedChoices.checkName 2 name then
      throw s!"expected identifier, got {name} in {s}"
  return names

def block (name l r : String) (rest : Row) : Except String Block := do
  let [xs,ys] := rest.splitOn "/" | throw "expected one / between the two lists"
  return ⟨name,l,r,← xs.mapM labels,← ys.mapM labels⟩

structure Expansion where
  matrix : List Row
  blocks : List Block

def expand : List Row → Except String Expansion
  | [] => return ⟨[],[]⟩
  | row :: rs => do
    let d ← expand rs
    match row with
    | "groups" :: name :: l :: r :: rest =>
      -- Numeric table entries can follow an operation named groups.
      if (NamedChoices.natural name).isSome then return {d with matrix := row :: d.matrix}
      let b ← block name l r rest
      return ⟨b.row :: d.matrix,b :: d.blocks⟩
    | _ => return {d with matrix := row :: d.matrix}

def Block.Matches (b : Block) (q : Query) : Prop :=
  b.left = q.left.name ∧ b.right = q.right.name ∧
  b.xs.length = q.left.n + 1 ∧ b.ys.length = q.right.n + 1 ∧
  match q.path with
  | .direct a => a = b.groups.grid
  | .through .. => False

instance (b : Block) (q : Query) : Decidable (b.Matches q) := by
  unfold Block.Matches
  cases q.path <;> infer_instance

def Block.Resolved (b : Block) (ms : List Row) (program : String) : Prop :=
  match requestRows ms b.name program ⟨0,0,0,0⟩ with
  | .error _ => False
  | .ok q => b.Matches q

instance (b : Block) (ms : List Row) (program : String) : Decidable (b.Resolved ms program) := by
  unfold Block.Resolved
  cases requestRows ms b.name program ⟨0,0,0,0⟩ <;> infer_instance

def Aligned (rs ms : List Row) (program : String) : Prop :=
  match expand rs with
  | .error _ => False
  | .ok d => d.matrix = ms ∧ ∀ b ∈ d.blocks, b.Resolved ms program

def agrees (rs ms : List Row) (program : String) : Bool :=
  match expand rs with
  | .error _ => false
  | .ok d => decide (d.matrix = ms) && d.blocks.all fun b => decide (b.Resolved ms program)

theorem agrees_iff (rs ms : List Row) (program : String) :
    agrees rs ms program = true ↔ Aligned rs ms program := by
  unfold agrees Aligned
  cases expand rs <;> simp [List.all_eq_true]

structure Certificate (src matrix route program : String) (s : Sample) (c : Claim) : Prop where
  source : Aligned (rows src) (rows matrix) program
  result : Verified matrix route program s c

theorem certify {src matrix : String} {rs ms : List Row} {route program : String}
    {s : Sample} {c : Claim} (a : rows src = rs) (b : rows matrix = ms)
    (e : agrees rs ms program = true) (h : checkRows ms route program s c = true) :
    Certificate src matrix route program s c :=
  ⟨by rw [a,b]; exact (agrees_iff ..).mp e, (checkRows_iff b ..).mp h⟩

def Block.Explains (b : Block) (x y : Nat) : Prop :=
  ∃ (hx : x < b.xs.length) (hy : y < b.ys.length), b.groups.Shares ⟨x,hx⟩ ⟨y,hy⟩

theorem Block.Matches.iff_explains {b : Block} {q : Query} (h : b.Matches q)
    (x : Value q.left.n) (y : Value q.right.n) :
    q.path.relates x y ↔ b.Explains x.val y.val := by
  obtain ⟨_,_,m,n,e⟩ := h
  have hx : x.val < b.xs.length := by rw [m]; exact x.isLt
  have hy : y.val < b.ys.length := by rw [n]; exact y.isLt
  cases p : q.path with
  | through => rw [p] at e; exact False.elim e
  | direct a =>
    rw [p] at e
    change a = b.groups.grid at e
    subst a
    have idx : x.val * (q.right.n + 1) = x.val * b.ys.length := congrArg (x.val * ·) n.symm
    rw [Path.relates, edge, idx]
    have c := b.groups.cell ⟨x.val,hx⟩ ⟨y.val,hy⟩
    exact ⟨fun r => ⟨hx,hy,c.mp r⟩,fun ⟨_,_,t⟩ => c.mpr t⟩

end SquareKit.FiniteTheory.Comparison.Overlap

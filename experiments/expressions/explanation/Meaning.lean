import Source

/-! A mixed gate tree with an explicit choice of equation at each gate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Explanation
open Segment

theorem indirect (s u v : Word) :
    carry s (read s u) (read s v) = read s (u ++ v) :=
  roll_read s v u

inductive Label where
  | carry | indirect | roll
  deriving DecidableEq

inductive Tree where
  | a | b | c
  | join (label : Label) (left right : Tree)

def Tree.expr : Tree → Expr
  | .a => .a
  | .b => .b
  | .c => .c
  | .join .roll l r => .app r.expr l.expr
  | .join _ l r => .app l.expr r.expr

def Tree.raw (s : Word) (x y z : Summary s) : Tree → Summary s
  | .a => x
  | .b => y
  | .c => z
  | .join .roll l r => roll s (raw s x y z l) (raw s x y z r)
  | .join _ l r => carry s (raw s x y z l) (raw s x y z r)

theorem law (t : Tree) (s a b c : Word) :
    Tree.raw s (read s a) (read s b) (read s c) t =
      read s (t.expr.word a b c) := by
  induction t with
  | join key l r hl hr =>
    cases key <;> simp only [Tree.raw,Tree.expr,hl,hr]
    · exact carry_read ..
    · exact indirect ..
    · exact roll_read ..
  | _ => rfl

def Tree.site (t : Tree) : List Bool → Option Tree
  | [] => some t
  | d :: ds => match t with
    | .join _ l r => (if d then r else l).site ds
    | _ => none

def Tree.witness (t : Tree) (path : List Bool) : Option Label :=
  match t.site path with
  | some (.join key _ _) => some key
  | _ => none

theorem faithful (t : Tree) (k : Provider) (s a b c : Word) :
    execute k t.expr s (read s a) (read s b) (read s c) [] () =
      (Tree.raw s (read s a) (read s b) (read s c) t,()) := by
  rw [projected, law]

theorem separates (t : Tree) (a b c w : Word) (h : t.expr.word a b c ≠ w) :
    Tree.raw w (read w a) (read w b) (read w c) t ≠ read w w := by
  rw [law]
  exact fun same => h ((test_exact ..).mp same)

private theorem ambiguous (l r : Tree) (s a b c : Word) :
    Tree.raw s (read s a) (read s b) (read s c) (.join .carry l r) =
      Tree.raw s (read s a) (read s b) (read s c) (.join .indirect l r) ∧
    (Tree.join .carry l r).witness [] ≠ (Tree.join .indirect l r).witness [] :=
  ⟨rfl,by simp [Tree.witness,Tree.site]⟩

private theorem masked (a b c : Word) :
    (Tree.expr (.join .carry .c (.join .roll .a .b)) |>.word a b c).length =
      (requested.word a b c).length := by
  simp [Tree.expr,requested,Expr.word,Expr.fold,Nat.add_comm]

private theorem sample :
    let t := Tree.join .roll .a .b
    Tree.raw [false,true] (read [false,true] [false]) (read [false,true] [true])
      (read [false,true] []) t ≠ read [false,true] [false,true] :=
  separates (.join .roll .a .b) [false] [true] [] [false,true] (by decide)

end Explanation

import Stored

/-! The slot and retaining-slot opcodes use a single natural address each.
Expansion recovers the fully projected stack program before execution. -/
namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

namespace Block

def expand : {a b : Ty} → {s t : List Ty} → Block a s b t → Block a s b t
  | _, _, _, _, .straight p => .straight p
  | _, _, s, _, .get i => .straight (compileCode (args _ i) s)
  | _, _, s, _, .retain i => .straight (StackMachine.retain (args _ i) s)
  | _, _, _, _, .seq p q => .seq p.expand q.expand
  | _, _, _, _, .test p q => .test p.expand q.expand
  | _, _, _, _, .loop m p => .loop m p.expand

theorem execute_expand (event : Bool → List Bool) (p : Block a s b t)
    (x : Val Runs a × Stack Runs s) :
    p.expand.execute event x = p.execute event x := by
  induction p with
  | straight | get | retain => rfl
  | seq p q ih jh => simp only [expand, execute, ih, jh]
  | test p q ih jh =>
    rcases x with ⟨⟨u, g⟩, z⟩
    simp only [expand, execute, ih, jh]
  | loop m p ih =>
    rcases x with ⟨⟨u, ps⟩, z⟩
    simp only [expand, execute, ih]

end Block

theorem expands (m : Mode) (p : P n) (s : List Ty) :
    (lower m p s true).expand = lower m p s := by
  induction p generalizing s with
  | pure | emit | fail | read => rfl
  | alt p q ih jh | branch _ p q ih jh | seq p q ih jh =>
    simp only [lower, Bool.false_eq_true, ite_false, ite_true, both, save, Block.expand, ih, jh]
    all_goals erw [jh []]

theorem bound (m : Mode) (p : P n) (s : List Ty) :
    (lower m p s true).size ≤ 21 * nodes p := by
  induction p generalizing s with
  | pure | emit | fail | read => simp only [lower, ite_true, atom, Block.size, Program.instructions, nodes]; decide
  | @alt n p q ih jh =>
    simp only [lower, both, save, Block.size, Program.instructions, nodes]
    have := ih (Env n :: s)
    have := jh (.base :: s)
    omega
  | branch i p q ih jh =>
    simp only [lower, ite_true, Block.size, nodes]
    have := ih s
    have := jh s
    omega
  | @seq n p q ih jh =>
    simp only [lower, save, Block.size, Program.instructions, nodes]
    have := ih (Env n :: s)
    have h : Block.size (a := .prod (Env n) .base) (lower m q [] true) ≤ 21 * nodes q := jh []
    omega

end HistoryBlocks

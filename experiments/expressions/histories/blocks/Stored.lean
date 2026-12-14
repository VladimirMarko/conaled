import LowerBlocks

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

/-- Count every Block and Program constructor, including sequencing and
empty programs. Count each cons with its instruction as a single site. -/
def Block.size : {a b : Ty} → {s t : List Ty} → Block a s b t → Nat
  | _, _, _, _, .straight p => p.instructions + 2
  | _, _, _, _, .get _ | _, _, _, _, .retain _ => 2
  | _, _, _, _, .seq p q | _, _, _, _, .test p q => p.size + q.size + 1
  | _, _, _, _, .loop _ p => p.size + 1

theorem load (n : Nat) (i : Fin n) (s : List Ty) :
    (compileCode (args n i) s).instructions = i.val + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Program.cons .fst (compileCode (args n i) s)).instructions = i.val + 1 + 1
      rw [Program.instructions]
      rw [ih]
      omega

theorem size_save (p : Block a (a :: s) b (a :: s)) : (save p).size = p.size + 10 := by
  simp only [save, Block.size, Program.instructions]
  omega

theorem size_both (p : Block a (a :: s) .base (a :: s))
    (q : Block a (.base :: s) .base (.base :: s)) :
    (both p q).size = p.size + q.size + 21 := by
  simp only [both, Block.size, size_save, Program.instructions]
  omega

def stored : {n : Nat} → P n → Nat
  | _, .read i => i.val + 3
  | _, .pure _ | _, .emit _ | _, .fail => 4
  | _, .alt p q => stored p + stored q + 21
  | _, .branch i p q => stored p + stored q + i.val + 9
  | _, .seq p q => stored p + stored q + 12

theorem size_eq (m : Mode) (p : P n) (s : List Ty) : (lower m p s).size = stored p := by
  induction p generalizing s with
  | pure | emit | fail => rfl
  | read i => rw [lower, ite_eq_right (by decide), Block.size, load, stored]
  | alt p q ih jh => rw [lower, size_both, ih, jh, stored]
  | branch i p q ih jh =>
    simp only [lower, Bool.false_eq_true, ite_false, Block.size, retain_instructions, load, ih, jh, stored]
    omega
  | seq p q ih jh =>
    simp only [lower, Block.size, size_save, ih, stored]
    erw [jh []]
    omega

def nodes : {n : Nat} → P n → Nat
  | _, .alt p q | _, .branch _ p q | _, .seq p q => nodes p + nodes q + 1
  | _, .read _ | _, .pure _ | _, .emit _ | _, .fail => 1

def addresses : {n : Nat} → P n → Nat
  | _, .read i => i.val
  | _, .branch i p q => addresses p + addresses q + i.val
  | _, .alt p q | _, .seq p q => addresses p + addresses q
  | _, .pure _ | _, .emit _ | _, .fail => 0

theorem linear (p : P n) : stored p ≤ 21 * nodes p + addresses p := by
  induction p <;> simp only [stored, nodes, addresses] <;> omega

theorem depth_bound (p : P n) (d : Nat) (h : n + nodes p ≤ d) :
    addresses p ≤ nodes p * d := by
  induction p with
  | read i =>
    rw [nodes] at h
    rw [addresses, nodes, one_mul]
    omega
  | pure | emit | fail => exact Nat.zero_le _
  | alt p q ih jh | branch _ p q ih jh | seq p q ih jh =>
    rw [nodes] at h
    have l := ih (by omega)
    have r := jh (by omega)
    simp only [addresses, nodes, Nat.add_mul, one_mul]
    omega

theorem polynomial (m : Mode) (p : P n) (s : List Ty) :
    (lower m p s).size ≤ 21 * nodes p + nodes p * (n + nodes p) := by
  rw [size_eq]
  exact (linear p).trans (Nat.add_le_add_left (depth_bound p _ le_rfl) _)

end HistoryBlocks

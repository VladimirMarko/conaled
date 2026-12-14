import Blocks

/-! The call strategy can be changed without increasing either the number
of executed instructions or the number of body entries. List scans differ. -/
namespace HistoryBlocks
open Branches HistoryCost

structure Count where
  read : Bill → Nat
  plus : ∀ a b, read (a.plus b) = read a + read b
  list : ∀ s p c, read ⟨0, {scans := s, pairs := p, copied := c}⟩ = 0

def steps : Count := ⟨Bill.steps, fun _ _ => rfl, fun _ _ _ => rfl⟩
def entries : Count := ⟨fun a => a.work.invokes, fun _ _ => rfl, fun _ _ _ => rfl⟩

namespace Count
variable (w : Count)

theorem nil : w.read {} = 0 := w.list 0 0 0

theorem cons (k : Bool → Answer) (p) (ps : Runs) :
    w.read (each k (p :: ps)).2 = w.read (k p.2).2 + w.read (each k ps).2 := by
  rcases p with ⟨xs, b⟩
  simp only [each, w.plus, w.list, zero_add]

theorem zero (k : Bool → Answer) (h : ∀ b, w.read (k b).2 = 0) (ps : Runs) :
    w.read (each k ps).2 = 0 := by
  induction ps with
  | nil => exact w.nil
  | cons p ps ih => rw [w.cons, ih, h, zero_add]

theorem cost (k : Bool → Answer) (ps : Runs) :
    w.read (cache k ps).2 =
      (if (find ps).low then w.read (k false).2 else 0) +
      (if (find ps).high then w.read (k true).2 else 0) := by
  simp only [cache, w.plus, w.list, zero_add]
  rw [w.zero _ (by intro b; cases b <;> exact w.nil), add_zero]
  cases l : (find ps).low <;> cases h : (find ps).high <;>
    simp [once, needed, l, h, w.nil]

theorem le (k t : Bool → Answer) (h : ∀ b, w.read (k b).2 ≤ w.read (t b).2) (ps : Runs) :
    w.read (cache k ps).2 ≤ w.read (each t ps).2 := by
  induction ps with
  | nil => rw [w.cost]; simp [find]
  | cons p ps ih =>
    rw [w.cost] at ih
    rw [w.cost, w.cons]
    have m := h p.2
    cases e : p.2 <;> cases l : (find ps).low <;> cases r : (find ps).high <;>
      simp [find, e, l, r] at ih m ⊢ <;> omega

end Count
end HistoryBlocks

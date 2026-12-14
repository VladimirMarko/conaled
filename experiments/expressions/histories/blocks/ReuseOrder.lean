import Demand
import LowerBlocks

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

variable {a b c : Ty} {s t u : List Ty} {event : Bool → List Bool} {w : Count}

def Improves (event : Bool → List Bool) (w : Count) (p q : Block a s b t) : Prop :=
  ∀ x, p.run event x = q.run event x ∧
    w.read (p.execute event x).2 ≤ w.read (q.execute event x).2

namespace Improves

variable {p q : Block a s b t} {r l : Block b t c u}

theorem same (p : Block a s b t) : Improves event w p p := fun _ => ⟨rfl, le_rfl⟩

theorem seq (h : Improves event w p q) (k : Improves event w r l) :
    Improves event w (p.seq r) (q.seq l) := by
  intro x
  constructor
  · rw [Block.seq_eq, Block.seq_eq, (h x).1, (k _).1]
  · have e := (h x).1
    unfold Block.run at e
    simp only [Block.execute, w.plus, e]
    exact Nat.add_le_add (h x).2 (k _).2

theorem test {r l : Block a s b t} (h : Improves event w p q) (k : Improves event w r l) :
    Improves event w (p.test r) (q.test l) := by
  rintro ⟨⟨x, g⟩, z⟩
  simp only [Block.run, Block.execute, w.plus]
  cases bitOf g
  · exact ⟨(h _).1, Nat.add_le_add_left (h _).2 _⟩
  · exact ⟨(k _).1, Nat.add_le_add_left (k _).2 _⟩

theorem loop {p q : Block (.prod a .base) [] .base []} (h : Improves event w p q) :
    Improves event w (s := s) (.loop .remember p) (.loop .repeatCall q) := by
  rintro ⟨⟨x, ps⟩, z⟩
  constructor
  · rw [Block.loop_eq, Block.loop_eq]
    simp only [(h _).1]
  · simp only [Block.execute, applyBody, w.plus]
    apply Nat.add_le_add_left
    refine w.le _ _ ?_ _
    intro b
    simp only [chargeCall, w.plus]
    exact Nat.add_le_add_left (h _).2 _

theorem save {p q : Block a (a :: s) b (a :: s)} (h : Improves event w p q) :
    Improves event w (HistoryBlocks.save p) (HistoryBlocks.save q) :=
  seq (same _) (seq h (same _))

end Improves

theorem order (event : Bool → List Bool) (w : Count) (p : P n) (s : List Ty) :
    Improves event w (lower .remember p s) (lower .repeatCall p s) := by
  induction p generalizing s with
  | pure | emit | fail | read => exact .same _
  | branch i p q ih jh => exact .seq (.same _) (.test (ih _) (jh _))
  | alt p q ih jh => exact .seq (.save (ih _)) (.seq (.same _) (.seq (jh _) (.same _)))
  | seq p q ih jh => exact .seq (.save (ih _)) (.loop (jh []))

end HistoryBlocks

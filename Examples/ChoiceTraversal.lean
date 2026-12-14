import Examples.ChoiceFamilies
import Applications.Stack.Traversal

/-! The second choice determines the size of the returned fiber. Store the
size and the element together, using a product as the leaf type. -/
namespace SquareKit.GuardedChoices
open FirstOrderCompiler FlagPacket
open StackMachine.Traversal

def choices : Traversal.Query Prim [.base] (.prod .base .base) 2 :=
  table (choice newest) (choice newest) (.pair size dataTerm)

def catalogue (k : Nat) : Array (Array (Nat × Nat)) :=
  (execute interpret (build interpret choices) ((), k)).1

def findChoice (k i j : Nat) :=
  (catalogue k)[i]?.bind fun row => row[j]?

theorem inspect (k i j m v : Nat) :
    findChoice k i j = some (m, v) ↔
      Display.Valid interpret stage2 ((((), k), i), j) ∧
        eval interpret size ((((), k), i), j) = m ∧
        eval interpret dataTerm ((((), k), i), j) = v := by
  change ((render interpret (choice newest) (choice newest) (.pair size dataTerm)
    ((), k))[i]?.bind fun row => row[j]?) = _ ↔ _
  rw [StackMachine.Traversal.lookup]
  simp only [stage2, stage1, base, Display.Valid, true_and, eval]
  split <;> simp_all

theorem admitted (x : Display.Point interpret stage2) :
    findChoice x.val.1.1.2 x.val.1.2 x.val.2 =
      some ((chosen.observe x).1, (chosen.observe x).2.val) := by
  exact (inspect _ _ _ _ _).mpr ⟨x.property, rfl, rfl⟩

theorem finite (k i j m v : Nat) (h : findChoice k i j = some (m,v)) : v < m := by
  obtain ⟨ok, rfl, rfl⟩ := (inspect _ _ _ _ _).mp h
  exact chosen.valid ⟨_, ok⟩

example : catalogue 0 = #[#[(1, 0)]] := by decide
example : catalogue 5 = #[#[(1, 0)], #[(1, 0), (7, 6)]] := by decide

/-- Keeping empty inner arrays is observable. A flat traversal that drops
empty rows loses the first choice. -/
example :
    render (Γ := [.base]) interpret (choice newest) newest newest ((), 5) = #[#[], #[0]] := by decide

end SquareKit.GuardedChoices

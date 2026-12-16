import Main
namespace Registers
open Starter

/-- Exchange the names assigned to the two outer slots at every reference.
The inner unpack keeps its usual slot order. -/
def swapped (p : Pair) : Word :=
  List.replicate (run (lengths p) (select 1 0)) true

theorem swapped_value (p : Pair) :
    swapped p =
      (let q := p.1.length % 2
       let r := p.1.length / 2
       let a := 2 * q + p.2.length
       List.replicate (2 * (2 * (a / 2) + r) + (2 * (a % 2) + a)) true) := by
  unfold swapped
  rw [agree]
  rfl

theorem invisible (p : Pair) (h : p.1.length / 2 = p.1.length % 2) :
    entry.execute p = swapped p := by
  rw [installed, swapped_value]
  simp only [formula, h]

def observe (f : Pair → Word) (args : List String) : Except String String := do
  let p ← entry.parse args
  return entry.display (f p)

theorem empty_check :
    observe entry.execute ["-", "-"] = .ok "-" ∧
    observe swapped ["-", "-"] = .ok "-" := ⟨rfl, rfl⟩

theorem eleven_check :
    observe entry.execute ["101", "1"] = .ok "11111111111" ∧
    observe swapped ["101", "1"] = .ok "11111111111" := ⟨rfl, rfl⟩

theorem distinguish :
    observe entry.execute ["1", "-"] = .ok "11" ∧
    observe swapped ["1", "-"] = .ok "111111" := ⟨rfl, rfl⟩

theorem wrong : ¬ expected ([true], []) (swapped ([true], [])) := by
  unfold expected
  decide

end Registers

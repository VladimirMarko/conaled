import Examples.FactorLibrary

/-! Compose factors before or after a stored segment. -/
namespace Segment
open FactorModel

abbrev Word := List Bool
abbrev Summary (s : Word) := Cell (window s)
abbrev read (s u : Word) : Summary s := project (window s) u

def roll (s : Word) (a b : Summary s) : Summary s := b * a
def carry (s : Word) (a b : Summary s) : Summary s := a * b

theorem roll_read (s u v : Word) :
    roll s (read s u) (read s v) = read s (v ++ u) :=
  (product (window s) v u).symm

theorem carry_read (s u v : Word) :
    carry s (read s u) (read s v) = read s (u ++ v) :=
  (product (window s) u v).symm

theorem collision (s u v : Word) (hu : u ++ v ∉ (window s).words)
    (hv : v ++ u ∉ (window s).words) :
    roll s (read s u) (read s v) = carry s (read s u) (read s v) := by
  rw [roll_read, carry_read]
  simp [read, project, hu, hv]

theorem detects (u v : Word) :
    roll (u ++ v) (read (u ++ v) u) (read (u ++ v) v) =
      carry (u ++ v) (read (u ++ v) u) (read (u ++ v) v) ↔ v ++ u = u ++ v := by
  rw [roll_read, carry_read]
  exact ⟨fun h => (FactorModel.reflect _ ((mem_factors _ _).mpr (List.infix_refl _)) h.symm).symm,
    fun h => congrArg (read (u ++ v)) h⟩

end Segment

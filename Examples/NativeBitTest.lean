import Examples.NativeBitStable

/-! Test all source names and pairs instead of enumerating terms of unbounded depth. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed.Images
open DependentPairTheoryTransport Query
variable {V W : Type} {G : Frame V} {H : Frame W} (u : Images G H)

def inside [DecidableEq W] (x : IndexTerm W) : IndexTerm W → Bool
  | .var j => matchWord x (.var j)
  | .successor y => matchWord x (.successor y) || inside x y
  | .double y => matchWord x (.double y) || inside x y

theorem inside_iff [DecidableEq W] (x y : IndexTerm W) :
    inside x y = true ↔ x.Below y := by
  induction y <;> simp [inside, IndexTerm.Below, match_iff, *]

variable [DecidableEq V] [DecidableEq W]

def pairOK (i j : V) : Bool :=
  match u.fiber i, u.fiber j with
  | none, none => !(inside (u.word i) (u.word j)) || decide (i = j)
  | some w, some t =>
    !(matchWord w t && decide (u.origin (some i) = u.origin (some j))) || decide (i = j)
  | _, _ => true

def chosenOK (i : V) : Bool :=
  match u.fiber i with
  | some (.successor _) => (u.origin (some i)).isSome
  | _ => true

omit [DecidableEq V] [DecidableEq W] in
theorem chosen_iff (i : V) :
    u.chosenOK i = true ↔ ∀ w, u.fiber i = some (.successor w) → u.origin (some i) ≠ none := by
  unfold chosenOK
  cases u.fiber i with
  | none => simp
  | some w => cases w <;> cases u.origin (some i) <;> simp

theorem pair_iff (i j : V) : u.pairOK i j = true ↔
    (Root G i → Root G j → (u.word i).Below (u.word j) → i = j) ∧
    (∀ w, u.fiber i = some w → u.fiber j = some w →
      u.origin (some i) = u.origin (some j) → i = j) := by
  rw [← u.root_iff, ← u.root_iff]
  unfold pairOK
  cases u.fiber i <;> cases u.fiber j <;>
    simp [Bool.eq_false_iff, inside_iff, match_iff] <;> grind

/-- Finiteness is required only for source names. No depth bound
on requests or enumeration of target terms enters the decision. -/
def verify [Fintype V] : Bool :=
  decide (∀ i : V, u.chosenOK i = true ∧ ∀ j : V, u.pairOK i j = true)

theorem verify_iff [Fintype V] : u.verify = true ↔ u.Stable := by
  rw [verify, decide_eq_true_eq, show u.Stable ↔ u.Separate from ⟨u.required, u.sufficient⟩]
  simp only [chosen_iff, pair_iff]
  exact ⟨fun h => ⟨fun i j => ((h i).2 j).1, fun i j => ((h i).2 j).2, fun i => (h i).1⟩,
    fun h i => ⟨h.2.2 i, fun j => ⟨h.1 i j,h.2.1 i j⟩⟩⟩

end SquareKit.NativeBit.Reflection.Telescope.Computed.Images

import Labels
namespace SquareKit.DependentTheoryMaps.Rules
variable {J : Type} {R : Rules.{0,0} J} [DecidableEq J]

/-- One unit per compared judgment. -/
def probes (j : J) : R.Table → Nat
  | [] => 0
  | e :: xs => if e.1 = j then 1 else 1 + probes j xs

theorem probes_le (j : J) (xs : R.Table) : probes j xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [probes, List.length_cons]
    split <;> omega

/-- Full premise scan. A short circuit can use fewer probes on failure. -/
def bill (xs : R.Table) (r : R.Label) : Nat :=
  (List.ofFn fun i => probes (R.premise r i) xs).sum

def waves (rs : List R.Label) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k+1 =>
    let xs := explore (R := R) rs k
    waves rs k ++ [(xs.length,rs.length,(rs.map (bill xs)).sum)]

def costs (rs : List R.Label) (n : Nat) (j : J) :=
  (waves (R := R) rs n, probes j (explore (R := R) rs n))

def nodes : {j : J} → R.Closed j → Nat
  | _, .hyp h => nomatch h
  | _, .rule _ d => 1 + (List.ofFn fun i => nodes (d i)).sum

/-- Re-read one table entry per proof edge to reconstruct the witness. -/
def edges (xs : R.Table) : {j : J} → R.Closed j → Nat
  | _, .hyp h => nomatch h
  | _, .rule r d =>
    (List.ofFn fun i => probes (R.premise r i) xs + edges xs (d i)).sum

end SquareKit.DependentTheoryMaps.Rules

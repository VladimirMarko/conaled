import SquareKit.DependentTheoryMaps

namespace SquareKit.DependentTheoryMaps.Rules
variable {J : Type} (R : Rules.{0,0} J)

abbrev Closed := Derivation R (fun _ => Empty)
abbrev Table := List (Σ j, R.Closed j)

variable {R} [DecidableEq J]

def read (xs : R.Table) (j : J) : Option (R.Closed j) :=
  xs.findSome? fun e => if h : e.1 = j then some (h ▸ e.2) else none

def fire (xs : R.Table) (r : R.Label) : Option (Σ j, R.Closed j) :=
  let ds := fun i => read xs (R.premise r i)
  if h : ∀ i, (ds i).isSome then
    some ⟨_,.rule r fun i => (ds i).get (h i)⟩
  else none

def explore (rs : List R.Label) : Nat → R.Table
  | 0 => []
  | n+1 =>
    let xs := explore rs n
    xs ++ rs.filterMap (fire xs)

theorem hit (xs : R.Table) (j : J) :
    (read xs j).isSome ↔ ∃ e ∈ xs, e.1 = j := by
  induction xs with
  | nil => simp [read]
  | cons e xs ih =>
    by_cases h : e.1 = j
    · simp [read, h]
    · simp [read] at ih
      simp [read, h]

theorem seen {rs : List R.Label} (hr : r ∈ rs)
    (h : ∀ i, (read (explore (R := R) rs n) (R.premise r i)).isSome) :
    (read (explore (R := R) rs (n+1)) (R.conclusion r)).isSome := by
  rw [hit, explore]
  let ds := fun i => read (explore (R := R) rs n) (R.premise r i)
  refine ⟨⟨_, .rule r fun i => (ds i).get (h i)⟩, ?_, rfl⟩
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨r,hr, by unfold fire; exact dite_eq_left h⟩

private theorem common {k : Nat} (p : Fin k → Nat → Prop)
    (h : ∀ i, ∃ m, ∀ n ≥ m, p i n) : ∃ m, ∀ n ≥ m, ∀ i, p i n := by
  induction k with
  | zero => exact ⟨0, fun _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := ih (fun i => p i.succ) (fun i => h i.succ)
    exact ⟨max a b, fun n hn => Fin.cases (ha n (by omega)) (hb n (by omega))⟩

theorem complete (rs : Nat → List R.Label) (fair : ∀ r, ∃ m, ∀ n ≥ m, r ∈ rs n)
    (d : R.Closed j) :
    ∃ m, ∀ n ≥ m, ∀ k ≥ m, (read (explore (R := R) (rs n) k) j).isSome := by
  induction d with
  | hyp h => exact nomatch h
  | rule r ds ih =>
    obtain ⟨a,ha⟩ := fair r
    obtain ⟨b,hb⟩ := common
      (fun i m => ∀ n ≥ m, ∀ k ≥ m,
        (read (explore (R := R) (rs n) k) (R.premise r i)).isSome)
      (fun i => by
        obtain ⟨m,hm⟩ := ih i
        exact ⟨m, fun t ht n hn k hk => hm n (by omega) k (by omega)⟩)
    refine ⟨max a (b+1), ?_⟩
    intro n hn k hk
    cases k with
    | zero => omega
    | succ k => exact seen (ha n (by omega)) (fun i => hb b (by omega) i n (by omega) k (by omega))

def ask (rs : Nat → List R.Label) (j : J) (n : Nat) :=
  read (explore (R := R) (rs n) n) j

theorem succeeds_iff (rs : Nat → List R.Label) (fair : ∀ r, ∃ m, ∀ n ≥ m, r ∈ rs n)
    (j : J) : (∃ n, (R.ask rs j n).isSome) ↔ Nonempty (R.Closed j) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨(R.ask rs j n).get h⟩
  · rintro ⟨d⟩
    obtain ⟨n,h⟩ := complete rs fair d
    exact ⟨n, h n (Nat.le_refl n) n (Nat.le_refl n)⟩
end SquareKit.DependentTheoryMaps.Rules

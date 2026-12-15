import Std

/-! Transport a selected element through a replacement of a half-open
range. The reference splices a parallel bit vector and then removes
marks that have lost their role in the surrounding context. -/
namespace Incremental.Splice
variable {A : Type}

structure Edit (A : Type) where
  start : Nat
  count : Nat
  insert : List A
  deriving Repr, DecidableEq

def Edit.replace (e : Edit A) (xs : List A) :=
  xs.take e.start ++ (e.insert ++ xs.drop (e.start + e.count))

def Edit.move (e : Edit A) (p : Option Nat) : Option Nat :=
  p.bind fun i =>
    if i < e.start then some i
    else if i < e.start + e.count then none
    else some (e.start + e.insert.length + (i - (e.start + e.count)))

def Edit.markers (e : Edit A) : Edit Bool :=
  ⟨e.start, e.count, List.replicate e.insert.length false⟩

def Tracks (bits : List Bool) (p : Option Nat) : Prop :=
  ∀ i, bits[i]? = some true ↔ p = some i

variable {bits : List Bool} {p : Option Nat}

def pin (n k : Nat) := (List.range n).map fun i => i == k

theorem pin_tracks (n k : Nat) :
    Tracks (pin n k) (if k < n then some k else none) := by
  intro i
  by_cases hi : i < n
  · simp only [pin, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    split <;> simp <;> omega
  · rw [List.getElem?_eq_none (show (pin n k).length ≤ i by simpa [pin] using Nat.le_of_not_lt hi)]
    split <;> simp
    omega

theorem Tracks.move (h : Tracks bits p) (e : Edit A) (ok : e.start ≤ bits.length) :
    Tracks (e.markers.replace bits) (e.move p) := by
  intro j
  simp only [Edit.markers, Edit.replace, List.getElem?_append, List.length_take,
    Nat.min_eq_left ok, List.length_replicate, List.getElem?_take, List.getElem?_replicate,
    List.getElem?_drop]
  (repeat' split) <;> (try simp only [h _]) <;> cases p with
  | none => simp [Edit.move]
  | some i =>
    simp only [Edit.move, Option.bind_some]
    (repeat' split) <;> simp <;> omega

def prune (allowed : Nat → Bool) (xs : List Bool) :=
  xs.mapIdx fun i b => b && allowed i

theorem Tracks.prune (h : Tracks bits p) (allowed : Nat → Bool) :
    Tracks (Splice.prune allowed bits) (p.filter allowed) := by
  intro i
  rw [Option.filter_eq_some_iff, ← h]
  simp only [Splice.prune, List.getElem?_mapIdx]
  cases bits[i]? with
  | none => simp
  | some b => simp

theorem Tracks.scan (h : Tracks bits p) : bits.idxOf? true = p := by
  apply Option.ext
  intro i
  rw [List.idxOf?_eq_some_iff]
  constructor
  · rintro ⟨hi,he,_⟩
    exact (h i).mp (List.getElem?_eq_some_iff.mpr ⟨hi,he⟩)
  · intro hp
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp ((h i).mpr hp)
    refine ⟨hi,he,?_⟩
    intro j hj eq
    have hq := (h j).mp (List.getElem?_eq_some_iff.mpr ⟨Nat.lt_trans hj hi,eq⟩)
    simp [hp, Nat.ne_of_gt hj] at hq

theorem Edit.length_markers (e : Edit A) {xs : List A} (h : bits.length = xs.length) :
    (e.markers.replace bits).length = (e.replace xs).length := by
  simp [Edit.replace, Edit.markers, h]

/-- Even when replacement text is identical it has no preimage
under this transport. A surviving element retains its value. -/
theorem Edit.survives (e : Edit A) {xs : List A} (ok : e.start ≤ xs.length)
    {i j : Nat} (h : e.move (some i) = some j) :
    (j < e.start ∨ e.start + e.insert.length ≤ j) ∧ (e.replace xs)[j]? = xs[i]? := by
  simp only [Edit.move, Option.bind_some] at h
  simp only [Edit.replace, List.getElem?_append, List.length_take, Nat.min_eq_left ok,
    List.getElem?_take, List.getElem?_drop]
  split at h <;> (try split at h) <;> (repeat' split) <;> simp_all <;> try omega
  exact ⟨.inr (by omega), congrArg (fun n => xs[n]?) (by omega)⟩

end Incremental.Splice

import Semantics

namespace Cut
open FactorModel

def upto (alphabet : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun x => (upto alphabet n).map (x :: ·)

theorem mem_upto (a s : List X) (n : Nat) :
    s ∈ upto a n ↔ s.length ≤ n ∧ ∀ x ∈ s, x ∈ a := by
  induction n generalizing s with
  | zero => cases s <;> simp [upto]
  | succ n ih =>
    cases s with
    | nil => simp [upto]
    | cons x s =>
      simp [upto, ih]
      grind

def geometric (k : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + k * geometric k n

theorem length_upto (a : List X) (n : Nat) : (upto a n).length = geometric a.length n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (b : List X) :
        (b.flatMap fun x => (upto a n).map (x :: ·)).length = b.length * geometric a.length n := by
      induction b with
      | nil => simp
      | cons x xs h =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, h,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [upto, List.length_cons, aux, geometric, Nat.add_comm]

def truncate [DecidableEq X] (s : List X) : Window X where
  words := upto s.eraseDups s.length
  left := by
    intro u v h
    rw [mem_upto] at h ⊢
    exact ⟨Nat.le_trans (by simp) h.1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩
  right := by
    intro u v h
    rw [mem_upto] at h ⊢
    exact ⟨Nat.le_trans (by simp) h.1, fun x hx => h.2 x (List.mem_append_right _ hx)⟩

theorem holds [DecidableEq X] (s : List X) : s ∈ (truncate s).words :=
  (mem_upto _ _ _).mpr ⟨Nat.le_refl _, by simp⟩

theorem length_size [DecidableEq X] (s : List X) :
    (states (truncate s)).length = geometric s.eraseDups.length s.length + 1 := by
  simp only [states, truncate, List.length_cons, List.length_map, length_upto]

theorem by_length [DecidableEq X] (p q : FreeMagma X) :
    FreeMagma.lift (input (truncate (word p))) p =
      FreeMagma.lift (input (truncate (word p))) q ↔ Identities.Valid p q :=
  detects_at p q _ (holds _)

end Cut

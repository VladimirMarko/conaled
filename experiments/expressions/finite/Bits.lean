import Streams

/-! Compare coordinate witnesses with Markov's principle for Boolean streams. -/

namespace Cut
open FreeMagma Identities FactorModel

def MarkovBits : Prop := ∀ s : Stream, (¬ ∀ i, s i = false) → ∃ i, s i = true

def readBit (i : Nat) (s : Stream) := s i

def FindColumn : Prop := ∀ p q : FreeMagma Stream, ¬ Valid p q →
  ∃ i, (word p).map (readBit i) ≠ (word q).map (readBit i)

theorem columns (s t : List Stream) (h : ∀ i, s.map (readBit i) = t.map (readBit i)) :
    s = t := by
  induction s generalizing t with
  | nil =>
    cases t
    · rfl
    · cases h 0
  | cons x s ih =>
    cases t with
    | nil => cases h 0
    | cons y t =>
      exact congrArg₂ List.cons (funext (fun i => (List.cons.inj (h i)).1))
        (ih t (fun i => (List.cons.inj (h i)).2))

theorem findColumn_iff : FindColumn ↔ MarkovBits := by
  constructor
  · intro find s h
    let z : Stream := fun _ => false
    obtain ⟨i, ne⟩ := find (of s) (of z)
      (fun v => h (fun i => congrFun (congrArg FreeSemigroup.head ((criterion _ _).mp v)) i))
    change [s i] ≠ [false] at ne
    refine ⟨i, ?_⟩
    cases e : s i
    · exact (ne (congrArg (fun a => [a]) e)).elim
    · rfl
  · intro mp p q h
    let diff : Stream := fun i => decide ((word p).map (readBit i) ≠ (word q).map (readBit i))
    obtain ⟨i, e⟩ := mp diff (by
      intro all
      apply h
      apply (criterion _ _).mpr
      apply spell_injective
      exact columns (word p) (word q) (fun j => by simpa [diff] using all j))
    exact ⟨i, of_decide_eq_true e⟩

#print axioms findColumn_iff
end Cut

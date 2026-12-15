import Examples.SearchPower

/-! Separate propositional recognition, stability and returning an actual witness. -/
namespace BoundedProbe.Numbered.Search

def Hit (p : Nat → Bool) := ∃ k, p k = true
def DecideBits := ∀ p : Nat → Bool, Hit p ∨ ¬ Hit p
def Markov := ∀ p : Nat → Bool, (¬ ∀ i, p i = false) → Hit p
/-- A returned index or a proof that no hit exists. -/
def Selection (p : Nat → Bool) := Sum {i : Nat // p i = true} (PLift (¬ Hit p))

/-- Two many-one reductions at the level of predicates. -/
structure Reduction (X : Type*) (P : X → Prop) where
  encode : (Nat → Bool) → X
  decode : X → Nat → Bool
  lower : ∀ p, P (encode p) ↔ Hit p
  upper : ∀ x, P x ↔ Hit (decode x)

namespace Reduction

variable {X : Type*} {P : X → Prop} (r : Reduction X P)
include r

theorem decision : (∀ x, P x ∨ ¬ P x) ↔ DecideBits := by
  constructor
  · intro f p
    exact (or_congr (r.lower p) (not_congr (r.lower p))).mp (f _)
  · intro f x
    exact (or_congr (r.upper x) (not_congr (r.upper x))).mpr (f _)

theorem stable_iff_markov : (∀ x, ¬¬ P x → P x) ↔ Markov := by
  constructor
  · intro f p a
    refine (r.lower p).mp (f _ fun no => a fun i => ?_)
    exact Bool.eq_false_iff.mpr (fun e => no ((r.lower p).mpr ⟨i,e⟩))
  · intro f x a
    refine (r.upper x).mpr (f _ fun all => a fun yes => ?_)
    obtain ⟨i,hi⟩ := (r.upper x).mp yes
    exact Bool.noConfusion (hi.symm.trans (all i))

end Reduction

def Witness (r : Family) := Sum {t : Code // Runs t r} (PLift (¬ ∃ t, Runs t r))

def extract (p : Nat → Bool) (w : Witness (request p)) : Selection p :=
  match w with
  | .inr no => .inr ⟨fun h => no.down ((iff_hit p).mpr h)⟩
  | .inl ⟨t,h⟩ =>
    match e : first p (bits t) with
    | none => False.elim (within_bits p h e)
    | some k => .inl ⟨k,(found p e).1⟩

def Available (r : Family) := ∃ t, Runs t r

def test (r : Family) (n : Nat) := (propose r n).isSome

theorem equivalent (r : Family) (h : Law r) : Available r ↔ Hit (test r) := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨(expand t).size,completes e⟩
  · rintro ⟨k,hk⟩
    unfold test at hk
    cases e : propose r k with
    | none => rw [e] at hk; contradiction
    | some t => exact ⟨t,accepts _ h e⟩

abbrev Problem := {r : Family // Law r}

def correspondence : Reduction Problem (fun r => Available r.val) where
  encode p := ⟨request p, natural p⟩
  decode r := test r.val
  lower := iff_hit
  upper r := equivalent _ r.property

def realize (r : Problem) (s : Selection (test r.val)) : Witness r.val :=
  match s with
  | .inr no => .inr ⟨fun h => no.down ((equivalent r.val r.property).mp h)⟩
  | .inl ⟨n,h⟩ =>
    match e : propose r.val n with
    | none => False.elim (by unfold test at h; rw [e] at h; contradiction)
    | some t => .inl ⟨t,accepts _ r.property e⟩

def fromBits (sel : ∀ p, Selection p) (r : Problem) : Witness r.val :=
  realize r (sel _)

def toBits (resolve : ∀ r : Problem, Witness r.val) (p : Nat → Bool) : Selection p :=
  extract p (resolve ⟨request p,natural p⟩)

theorem disjunction : (∀ r : Problem, Available r.val ∨ ¬ Available r.val) ↔ DecideBits :=
  correspondence.decision

theorem stability : (∀ r : Problem, ¬¬ Available r.val → Available r.val) ↔ Markov :=
  correspondence.stable_iff_markov

end BoundedProbe.Numbered.Search

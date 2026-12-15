import Positive

/-! Check an observer and seed by evaluating both trees in their finite model. -/

namespace Cut
open FactorModel FreeMagma Identities

inductive Clue (X : Type) where
  | length
  | position (i : Nat) (observe : X → Bool)

structure Exhibit (X : Type) where
  observe : X → Bool
  seed : List Bool

def Exhibit.run (e : Exhibit X) (p : FreeMagma X) :=
  lift (input (window e.seed) ∘ e.observe) p

def Exhibit.check (e : Exhibit X) (p q : FreeMagma X) : Bool :=
  decide (e.run p ≠ e.run q)

def propose (s t : List X) : Clue X → Option (X → Bool)
  | .length => if s.length = t.length then none else some (fun _ => false)
  | .position i f =>
    match s[i]?, t[i]? with
    | some x, some y => if f x = f y then none else some f
    | _, _ => none

def produce (p q : FreeMagma X) (c : Clue X) : Option (Exhibit X) := do
  let s := word p
  let f ← propose s (word q) c
  return ⟨f, s.map f⟩

theorem propose_sound {s t : List X} {c f} (ok : propose s t c = some f) :
    s.map f ≠ t.map f := by
  intro he
  unfold propose at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i ne
      apply ne
      simpa using congrArg List.length he
  · rename_i i g
    split at ok
    · rename_i x y a b
      split at ok
      · contradiction
      · cases ok
        have h := congrArg (fun xs : List Bool => xs[i]?) he
        simp only [List.getElem?_map, a, b, Option.map_some, Option.some.injEq] at h
        contradiction
    · contradiction

theorem produce_sound {p q : FreeMagma X} {c e} (ok : produce p q c = some e) :
    e.check p q = true := by
  obtain ⟨f, h, hf⟩ := Option.bind_eq_some_iff.mp ok
  cases hf
  apply decide_eq_true
  unfold Exhibit.run
  rw [color, color]
  exact fun d => propose_sound h (FactorModel.reflect _ ((mem_factors _ _).mpr (List.infix_refl _)) d)

theorem check_sound {p q : FreeMagma X} {e : Exhibit X} (h : e.check p q = true) :
    Counter p q ∧ ¬ Valid p q := by
  have ne : e.run p ≠ e.run q := of_decide_eq_true h
  let s := window e.seed
  exact ⟨⟨Cell s, inferInstance, inferInstance, states s, cover s, input s ∘ e.observe, ne⟩,
    fun valid => ne (valid _ (input s ∘ e.observe))⟩

#print axioms produce_sound
#print axioms check_sound
end Cut

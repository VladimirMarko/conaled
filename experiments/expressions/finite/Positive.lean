import Principles

/-! Separate invalidity from the existence of a particular refuting algebra. -/

namespace Cut
open FactorModel FreeMagma Identities

def Counter (p q : FreeMagma X) : Prop :=
  ∃ (A : Type) (_ : Semigroup A) (_ : DecidableEq A) (xs : List A),
    (∀ a, a ∈ xs) ∧ ∃ u : X → A, lift u p ≠ lift u q

def Positive (X : Type) : Prop :=
  ∀ p q : FreeMagma X, ¬ Valid p q → Counter p q

def Observable (X : Type) : Prop :=
  ∀ x y : X, x ≠ y → ∃ f : X → Bool, f x ≠ f y

def SplitCons (X : Type) : Prop :=
  ∀ (x y : X) (s t : List X), x :: s ≠ y :: t → x ≠ y ∨ s ≠ t

def grow (x : X) : List X → FreeMagma X
  | [] => of x
  | y :: ys => of x * grow y ys

theorem word_grow (x : X) (s : List X) : word (grow x s) = x :: s := by
  induction s generalizing x with
  | nil => rfl
  | cons y ys ih => rw [grow, word_fork, ih]; rfl

theorem grow_eq [Semigroup A] (u : X → A) {x y : X} {s t : List X}
    (h : u x = u y) (e : s.map u = t.map u) : lift u (grow x s) = lift u (grow y t) := by
  induction s generalizing t x y with
  | nil =>
    cases t
    · exact h
    · contradiction
  | cons z zs ih =>
    cases t with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨a, b⟩ := List.cons.inj e
      rw [grow, grow, map_mul, map_mul, ih a b]
      exact congrArg (· * lift u (grow w ws)) h

theorem necessary (pos : Positive X) : Observable X ∧ SplitCons X := by
  constructor
  · intro x y ne
    obtain ⟨A, m, d, _, _, u, bad⟩ := pos (of x) (of y)
      (fun h => ne (congrArg FreeSemigroup.head ((criterion _ _).mp h)))
    change u x ≠ u y at bad
    refine ⟨fun z => decide (u x = u z), ?_⟩
    simp [bad]
  · intro x y s t ne
    obtain ⟨A, m, d, _, _, u, bad⟩ := pos (grow x s) (grow y t) (by
      intro h
      have e : word (grow x s) = word (grow y t) := congrArg spell ((criterion _ _).mp h)
      rw [word_grow, word_grow] at e
      exact ne e)
    by_cases h : u x = u y
    · exact .inr (fun e => bad (grow_eq u h (congrArg (List.map u) e)))
    · exact .inl (fun e => h (congrArg u e))

theorem observe_lists (obs : Observable X) (split : SplitCons X) (s t : List X) (ne : s ≠ t) :
    ∃ f : X → Bool, s.map f ≠ t.map f := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact (ne rfl).elim
    | cons => exact ⟨fun _ => false, by simp⟩
  | cons x s ih =>
    cases t with
    | nil => exact ⟨fun _ => false, by simp⟩
    | cons y t =>
      rcases split x y s t ne with h | h
      · obtain ⟨f, hf⟩ := obs x y h
        exact ⟨f, fun e => hf (List.cons.inj e).1⟩
      · obtain ⟨f, hf⟩ := ih t h
        exact ⟨f, fun e => hf (List.cons.inj e).2⟩

theorem counter_of_map (p q : FreeMagma X) (f : X → Bool)
    (h : (word p).map f ≠ (word q).map f) : Counter p q := by
  let s := window ((word p).map f)
  refine ⟨Cell s, inferInstance, inferInstance, states s, cover s, input s ∘ f, ?_⟩
  rw [color, color]
  exact fun e => h (FactorModel.reflect s ((mem_factors _ _).mpr (List.infix_refl _)) e)

theorem positive_iff : Positive X ↔ Observable X ∧ SplitCons X := by
  refine ⟨necessary, ?_⟩
  rintro ⟨obs, split⟩ p q h
  obtain ⟨f, diff⟩ := observe_lists obs split (word p) (word q)
    (fun e => h ((criterion _ _).mpr (spell_injective e)))
  exact counter_of_map p q f diff

#print axioms positive_iff
end Cut

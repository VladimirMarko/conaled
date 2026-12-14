import Semantics

namespace Cut
open FactorModel
open FreeMagma Identities

def Separated (X : Type) : Prop :=
  ∀ x y : X, (∀ f : X → Bool, f x = f y) → x = y

theorem separated_lists (sep : Separated X) (s t : List X)
    (h : ∀ f : X → Bool, s.map f = t.map f) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t
    · rfl
    · cases h (fun _ => false)
  | cons x s ih =>
    cases t with
    | nil => cases h (fun _ => false)
    | cons y t =>
      exact congrArg₂ List.cons (sep x y (fun f => (List.cons.inj (h f)).1))
        (ih t (fun f => (List.cons.inj (h f)).2))

theorem color (f : X → Bool) (s : Window Bool) (p : FreeMagma X) :
    lift (input s ∘ f) p = project s ((word p).map f) := by
  induction p using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 p q hp hq => rw [map_mul, hp, hq, word_fork, List.map_append, product]

def Complete (X : Type) : Prop :=
  ∀ p q : FreeMagma X, FiniteAgreement p q → Valid p q

theorem exact_requirement : Complete X ↔ Separated X := by
  constructor
  · intro complete x y h
    have same : FiniteAgreement (of x) (of y) := by
      intro A _ _ _ _ u
      change u x = u y
      have e := h (fun v => decide (u x = u v))
      simpa using e
    exact congrArg FreeSemigroup.head ((criterion _ _).mp (complete _ _ same))
  · intro sep p q h
    apply (criterion _ _).mpr
    apply spell_injective
    apply separated_lists sep
    intro f
    let s := window ((word p).map f)
    have e := h _ (states s) (cover s) (input s ∘ f)
    rw [color, color] at e
    exact FactorModel.reflect s ((mem_factors _ _).mpr (List.infix_refl _)) e

theorem needs_dne (complete : Complete Prop) (P : Prop) (h : ¬¬P) : P := by
  have e : P = True := by
    apply exact_requirement.mp complete
    intro f
    cases (inferInstance : Decidable (f P = f True)) with
    | isTrue eq => exact eq
    | isFalse ne => exact (h (fun hp => ne (congrArg f (propext (iff_true_intro hp))))).elim
  exact e.mpr trivial

def Classifier : Prop := ∃ f : Prop → Bool, ∀ P : Prop, f P = true ↔ P

theorem classification (complete : Complete Prop) : Classifier := by
  have test : ∃ f : Prop → Bool, f True ≠ f False := by
    apply needs_dne complete
    intro h
    have e : True = False := by
      apply exact_requirement.mp complete
      intro f
      apply needs_dne complete
      exact fun ne => h ⟨f, ne⟩
    exact e.mp trivial
  obtain ⟨f, sep⟩ := test
  refine ⟨fun p => decide (f p = f True), fun p => ?_⟩
  rw [decide_eq_true_eq]
  constructor
  · intro he
    apply needs_dne complete
    intro np
    exact sep (he.symm.trans (congrArg f (propext (iff_false_intro np))))
  · exact fun hp => congrArg f (propext (iff_true_intro hp))

theorem all_alphabets : (∀ X : Type, Complete X) ↔ Classifier := by
  constructor
  · exact fun h => classification (h Prop)
  · rintro ⟨f, ok⟩ X
    apply exact_requirement.mpr
    intro x y h
    exact (ok (x = y)).mp ((h (fun a => f (x = a))).symm.trans ((ok _).mpr rfl))

#print axioms exact_requirement
#print axioms all_alphabets
end Cut

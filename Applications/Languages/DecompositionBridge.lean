import Applications.Convolution.WordDecomposition
import Applications.Languages.Witnesses

/-!
# Word decomposition witnesses and native parse witnesses

These equivalences keep both parses, with no finiteness assumption on a parse
fiber. Only the later weighted sum/cardinality observations need such finiteness.
The imports live here so the native witness and parser modules stay lightweight.
-/

namespace LanguageWitnesses

universe u

def Iso.toEquiv {A B : Type u} (e : Iso A B) : A ≃ B where
  toFun := e.forward
  invFun := e.backward
  left_inv := e.backward_forward
  right_inv := e.forward_backward

end LanguageWitnesses

namespace Convolution.WordDecomposition

universe u v

variable {α : Type u}

def concatEquiv (P Q : LanguageWitnesses.Language α) (w : List α) :
    (decomposition α).Product P Q w ≃ LanguageWitnesses.Concat P Q w where
  toFun t := ⟨t.1.1.1, t.1.1.2, mem_splits _ _ _ |>.mp t.1.2, t.2.1, t.2.2⟩
  invFun t := ⟨⟨(t.leftWord, t.rightWord), mem_splits _ _ _ |>.mpr t.joined⟩,
    t.leftParse, t.rightParse⟩
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

def nullableEquiv (P Q : LanguageWitnesses.Language α) :
    (decomposition α).Product P Q [] ≃ P [] × Q [] :=
  (concatEquiv P Q []).trans (LanguageWitnesses.nullableConcatIso P Q).toEquiv

def derivativeEquiv (P Q : LanguageWitnesses.Language α) (a : α) (w : List α) :
    (decomposition α).Product P Q (a :: w) ≃
      (P [] × Q (a :: w)) ⊕
        (decomposition α).Product (LanguageWitnesses.derivative P a) Q w :=
  (concatEquiv P Q (a :: w)).trans
    ((LanguageWitnesses.derivativeConcatIso P Q a w).toEquiv.trans
      (Equiv.sumCongr (Equiv.refl _) (concatEquiv _ _ w).symm))

theorem nonempty_concat (P Q : LanguageWitnesses.Language α) (w : List α) :
    Nonempty (LanguageWitnesses.Concat P Q w) ↔
      (decomposition α).recognition (fun u => Nonempty (P u)) (fun v => Nonempty (Q v)) w :=
  (concatEquiv P Q w).symm.nonempty_congr.trans
    ((decomposition α).nonempty_product P Q w)

/-- Select this enumeration explicitly when both parse families are finite. -/
@[instance_reducible] def concatFintype (P Q : LanguageWitnesses.Language α)
    [∀ w, Fintype (P w)] [∀ w, Fintype (Q w)] (w : List α) :
    Fintype (LanguageWitnesses.Concat P Q w) :=
  Fintype.ofEquiv ((decomposition α).Product P Q w) (concatEquiv P Q w)

open scoped BigOperators

theorem weighted_concat {P Q : LanguageWitnesses.Language α}
    [∀ w, Fintype (P w)] [∀ w, Fintype (Q w)] {R : Type v} [Semiring R]
    (p : ∀ w, P w → R) (q : ∀ w, Q w → R) (w : List α) :
    letI := concatFintype P Q w
    (∑ t : LanguageWitnesses.Concat P Q w, p t.leftWord t.leftParse *
      q t.rightWord t.rightParse) =
        Convolution.convolution (fun u => ∑ t : P u, p u t)
          (fun v => ∑ t : Q v, q v t) w := by
  let := concatFintype P Q w
  rw [← convolution_eq, ← (decomposition α).weighted_product p q w]
  exact Fintype.sum_equiv (concatEquiv P Q w).symm _ _ (fun _ => rfl)

theorem card_concat (P Q : LanguageWitnesses.Language α)
    [∀ w, Fintype (P w)] [∀ w, Fintype (Q w)] (w : List α) :
    letI := concatFintype P Q w
    Fintype.card (LanguageWitnesses.Concat P Q w) =
      Convolution.convolution (fun u => Fintype.card (P u))
        (fun v => Fintype.card (Q v)) w := by
  simpa using weighted_concat (fun _ _ => (1 : ℕ)) (fun _ _ => (1 : ℕ)) w

end Convolution.WordDecomposition

import SquareKit.GuardedTheory.Extension

/-! Relational comparison of operation meanings, with no assumptions on predicates. -/
namespace SquareKit.GuardedTheory.OperationRelation

universe u v w z

variable {S T : Signature.{u}} {A : Algebra.{u,v} S} {B : Algebra.{u,w} S}

def At (R : A.Carrier → B.Carrier → Prop) (s : S.Operation) : Prop :=
  ∀ (x : Fin (S.arity s) → A.Carrier) (y : Fin (S.arity s) → B.Carrier),
    (∀ i, R (x i) (y i)) → R (A.operation s x) (B.operation s y)

def Closed (A : Algebra.{u,v} S) (B : Algebra.{u,w} S) (R : A.Carrier → B.Carrier → Prop) :=
  ∀ s, At (A := A) (B := B) R s

theorem Closed.eval {R : A.Carrier → B.Carrier → Prop} (h : Closed A B R)
    {V : Type z} (t : Term S V) (x : V → A.Carrier) (y : V → B.Carrier)
    (hx : ∀ i, R (x i) (y i)) : R (t.eval A x) (t.eval B y) := by
  induction t with
  | leaf v => exact hx v
  | node op args ih => exact h op _ _ ih

/-- Testing small variable sets suffices. Each operation is recovered on its own finite set. -/
theorem closed_iff (R : A.Carrier → B.Carrier → Prop) :
    Closed A B R ↔ ∀ (V : Type) (t : Term S V) (x : V → A.Carrier) (y : V → B.Carrier),
      (∀ i, R (x i) (y i)) → R (t.eval A x) (t.eval B y) := by
  refine ⟨fun h _ t => h.eval t,?_⟩
  intro h s x y hx
  exact h (Fin (S.arity s)) (.app s .var) x y hx

/-- Reuse compatibility on the restriction and check only the added operations. -/
theorem closed_sum {M : Algebra.{u,v} (S.sum T)} {N : Algebra.{u,w} (S.sum T)}
    (R : M.Carrier → N.Carrier → Prop) :
    Closed M N R ↔ Closed M.restrictLeft N.restrictLeft R ∧
      ∀ s : T.Operation, At (A := M) (B := N) R (.inr s) := by
  refine ⟨fun h => ⟨fun s => h (.inl s),fun s => h (.inr s)⟩,?_⟩
  rintro ⟨left,right⟩ (s|s)
  · exact left s
  · exact right s

end SquareKit.GuardedTheory.OperationRelation

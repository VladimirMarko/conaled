import Correspondence

/-! Vary the answer algebra while keeping the author's six operations. -/
namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

structure Algebra where
  R : Type
  zero : R
  join : R → R → R

abbrev Family := (A : Algebra) → user_Term A.R

inductive Built : Family → Prop
  | val (x : Bool) : Built (fun A => user_val A.R x)
  | priv (x : Bool) : Built (fun A => user_priv A.R x)
  | pub (x : Bool) : Built (fun A => user_pub A.R x)
  | stop : Built (fun A => user_stop A.R A.zero)
  | alt {p q : Family} : Built p → Built q →
      Built (fun A => user_either A.R A.join (p A) (q A))
  | seq {p : Family} {f : Bool → Family} : Built p → (∀ x, Built (f x)) →
      Built (fun A => user_letIn A.R (p A) (fun x => f x A))

theorem Built.generated {p : Family} (g : Built p) (A : Algebra) :
    user_Generated A.R A.zero A.join (p A) := by
  intro C v a b z j l
  induction g with
  | val => exact v _
  | priv => exact a _
  | pub => exact b _
  | stop => exact z
  | alt _ _ ih jh => exact j _ _ ih jh
  | seq _ _ ih jh => exact l _ _ ih jh

def Respects (Q : Word → Word → Prop) (s u : Word → Word) :=
  ∀ w w', Q w w' → Q (s w) (u w')

def Uniform (p : Family) : Prop :=
  ∀ (A B : Algebra) (H : A.R → B.R → Prop), H A.zero B.zero →
    (∀ x x' y y', H x x' → H y y' → H (A.join x y) (B.join x' y')) →
    ∀ (Q : Word → Word → Prop) s t u v, Respects Q s u → Respects Q t v →
    ∀ (k : user_K A.R) (l : user_K B.R), (∀ b w w', Q w w' → H (k b w) (l b w')) →
    ∀ w w', Q w w' → H (p A s t k w) (p B u v l w')

theorem uniform {p : Family} (g : Built p) : Uniform p := by
  intro A B H z j Q s t u v a b
  induction g with
  | val x => exact fun _ _ h => h x
  | priv x => exact fun _ _ h _ _ e => h x _ _ (a _ _ e)
  | pub x => exact fun _ _ h _ _ e => h x _ _ (b _ _ e)
  | stop => exact fun _ _ _ _ _ _ => z
  | alt _ _ ih jh =>
    exact fun k l h w w' e => j _ _ _ _ (ih k l h w w' e) (jh k l h w w' e)
  | @seq p f _ _ ih jh =>
    intro k l h
    exact ih (fun x => f x A s t k) (fun x => f x B u v l) (fun x => jh x k l h)

end HistoryFamily

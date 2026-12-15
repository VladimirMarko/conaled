import Arity
import Project

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation
variable {S A B : Type} {n : S → Nat}

def fold (h : Handler n) (f : A → A → A) (d : Ops n A) (x y : A) (t : user_Term) :=
  meaningOf user_language A (user_makeAction S n h A f d x) Letter (fun i => byBit A i x y) t

def Respects (d : Ops n A) (e : Ops n B) (k : A → B) : Prop :=
  ∀ i x y, (∀ j, k (x j) = y j) → k (d i x) = e i y

/-- Use the authored action on both sides, installing the recovered handler on the implementation side. -/
theorem transport (h : Handler n) (law : Law h) (f : A → A → A) (g : B → B → B)
    (d : Ops n A) (e : Ops n B) (k : A → B) (x y : A) (t : user_Term)
    (hf : ∀ x y, k (f x y) = g (k x) (k y)) (hd : Respects d e k) :
    k (fold (install h) f d x y t) = fold h g e (k x) (k y) t := by
  rw [exact_install h law]
  apply transfer user_language A B (fun u v => k u = v)
    (user_makeAction S n h A f d x) (user_makeAction S n h B g e (k x)) _ Letter
    (fun i => byBit A i x y) (fun i => byBit B i (k x) (k y)) _ t
  · intro s p q r
    have l := r user_lhs (fun _ => x) (fun _ => k x) (fun _ => rfl)
    cases s
    · have j := r user_rhs (user_ignore A x) (user_ignore B (k x)) (fun _ => rfl)
      exact (hf _ _).trans (congrArg₂ g l j)
    · exact law A B f g d e _ _ _ _ k l
        (fun v => r user_rhs (user_newSlot A v) (user_newSlot B (k v)) (fun _ => rfl)) hf hd
  · intro i; cases i <;> rfl

end Capability

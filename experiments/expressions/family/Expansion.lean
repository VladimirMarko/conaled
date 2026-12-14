import Family
import Direct

namespace ScopedFamily

/-- A polymorphic handler can offer its own proof of recovery. Of all
homomorphisms only the folds from the free expression algebra are needed. -/
abbrev Handler := (A : Type) → (A → A → A) → A → (A → A) → A

def quoteHandler (h : Handler) := h Recipe .pair .seed .body

theorem recovery (h : Handler) :
    (∀ A f s b, (quoteHandler h).eval (A := A) f s b = h A f s b) ↔
    ∀ (A B : Type) f g s t b c (k : A → B), k s = t →
      (∀ a, k (b a) = c (k a)) → (∀ x y, k (f x y) = g (k x) (k y)) →
      k (h A f s b) = h B g t c := by
  constructor
  · intro e A B f g s t b c k seed body pair
    rw [← e, ← e B]
    exact Recipe.related (fun x y => k x = y) f g
      (fun {x y z w} a d => (pair x z).trans (congrArg₂ g a d))
      (quoteHandler h) seed (fun {x y} a => (body x).trans (congrArg c a))
  · intro law A f s b
    exact law Recipe A .pair f .seed s .body b (Recipe.eval f s b)
      rfl (fun _ => rfl) (fun _ _ => rfl)

open FreeMagma

def Plan.expand (p : Plan) : FreeMagma Bool := p.value (· * ·) (of false) (of true)

theorem Plan.fold (p : Plan) {A : Type} [Mul A] (u : Bool → A) :
    lift u p.expand = p.value (· * ·) (u false) (u true) :=
  Tree.related (fun a x => lift u a = x) (· * ·) (· * ·)
    (fun {a _ b _} h k => (map_mul (lift u) a b).trans (congrArg₂ (· * ·) h k))
    p.action p.program _ _ (by intro i; change Bool at i; cases i <;> rfl)

def Agree (p q : Plan) : Prop := ∀ (A : Type) [Semigroup A] (x y : A),
  p.value (· * ·) x y = q.value (· * ·) x y

theorem comparison (p q : Plan) : Agree p q ↔
    Identities.normalize p.expand = Identities.normalize q.expand := by
  rw [← Identities.criterion]
  constructor
  · intro h A _ u
    rw [p.fold, q.fold, h A]
  · intro h A _ x y
    have e := h A (fun i => if i then y else x)
    rw [p.fold, q.fold] at e
    exact e

end ScopedFamily

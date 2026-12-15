import Marked
import Examples.IndexedParserComposition

namespace LanguageWitnesses.IndexedCompositional
open SquareKit.IndexedCompositional
universe u v w
variable {α : Type u} {X : Index α → Type v} {Y : Index α → Type w}
  {i j : Index α}

inductive More (i : Index α) (X : Index α → Type v) : Index α → Type (max (u+1) v) where
  | newest : More i X i
  | other {k : Index α} : X k → More i X k

def push (v : Body X i) : ∀ k, More i X k → Body X k
  | _, .newest => v
  | _, .other x => .leaf x

def localTerm (v : Body X i) (t : Body (More i X) j) := t.bind (push v)

def lift (σ : ∀ k, X k → Body Y k) : ∀ k, More i X k → Body (More i Y) k
  | _, .newest => .leaf .newest
  | _, .other x => (σ _ x).map (fun _ => More.other)

theorem local_bind (v : Body X i) (t : Body (More i X) j) (σ : ∀ k, X k → Body Y k) :
    (localTerm v t).bind σ = localTerm (v.bind σ) (t.bind (lift σ)) := by
  unfold localTerm
  rw [Term.bind_assoc, Term.bind_assoc]
  congr 1
  funext k x
  cases x with
  | newest => rfl
  | other x =>
    simp only [push, Term.bind, lift, Term.map, Term.bind_assoc]
    exact (Term.bind_leaf _).symm

theorem local_replace {v w : Body X i} (same : Agrees v w) (t : Body (More i X) j) :
    Agrees (localTerm v t) (localTerm w t) := by
  apply replace
  intro k x
  cases x with
  | newest => exact same
  | other => intro ρ word h; rfl

end LanguageWitnesses.IndexedCompositional

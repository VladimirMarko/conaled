import Applications.Incremental.Ordered.Tables

/-! The tabulation exists in the proof. The tree stores elements of the
supplied monoid and the observer applies the root action directly. -/
namespace Incremental.Ordered
open LanguageDerivatives Sequences.OrderedSummary

variable {M A : Type} [Monoid M] {q : Nat}

theorem direct_transition (m : Machine A (Fin q)) (f : A → M) (act : M → Fin q → Fin q)
    (unit : ∀ s, act 1 s = s)
    (mul : ∀ x y s, act (x*y) s = act y (act x s))
    (letter_eq : ∀ a s, act (f a) s = m.next s a)
    (s : Fin q) (w : List A) :
    act (summary f w) s = (transition m w).get s := by
  let hom : M →* Table q := {
    toFun := fun z => Table.tabulate (act z)
    map_one' := Table.ext fun i => by simp [unit]
    map_mul' := fun a b => Table.ext fun i => by simp [mul] }
  have e : hom ∘ f = letter m := funext fun a => Table.ext fun i => by
    simp [hom,letter,letter_eq]
  have he : hom (summary f w) = transition m w :=
    (FreeMonoid.hom_map_lift hom f (FreeMonoid.ofList w)).trans
      (congrArg (fun g => summary g w) e)
  rw [← he]
  exact (Table.get_tabulate (act (summary f w)) s).symm

theorem direct_recognition (m : Machine A (Fin q)) (f : A → M) (act : M → Fin q → Fin q)
    (unit : ∀ s, act 1 s = s)
    (mul : ∀ x y s, act (x*y) s = act y (act x s))
    (letter_eq : ∀ a s, act (f a) s = m.next s a)
    (s : Fin q) (w : List A) (ps : List (Nat × A)) :
    let op := observe f (fun a => m.nullable (act a s))
    op.observe (op.replay (op.init w) ps) = m.run s (ps.foldl (substitutions A).update w) := by
  refine (history f (fun a => m.nullable (act a s)) w ps).trans ?_
  rw [← accept_eq, direct_transition m f act unit mul letter_eq]
  rfl

end Incremental.Ordered

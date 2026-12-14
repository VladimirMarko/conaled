import Applications.Stack.Comparison
import Examples.InterpretationReplay

/-! Restrict comparison to two-input programs. Share the arity
checks and the constant boundary with plain table models. -/
namespace SquareKit.FiniteTheory

open FirstOrderCompiler FirstOrderRelations
variable {σ : Vocabulary} {n m : Nat}

namespace Translation

structure Destination (σ : Vocabulary) (n : Nat) where
  target : Vocabulary
  images : MapOf σ target
  model : Model n

namespace Destination

def pulled (i : Destination σ n) {a b : Ty} (p : Op σ a b) :=
  Interpretation.pull i.images (meaning i.model) p

def result (i : Destination σ n) (t : Program σ) (x v : Value n) :=
  run i.model (Interpretation.translate i.images t) x v

theorem result_eq (i : Destination σ n) (t : Program σ) (x v : Value n) :
    i.result t x v = eval i.pulled t (((),x),v) := by
  rw [result,run_eq,Interpretation.eval_translate]
  rfl

def Preserves (r : Link n m) (i : Destination σ n) (j : Destination σ m) : Prop :=
  ∀ (t : Program σ) x v y w, r x y → r v w → r (i.result t x v) (j.result t y w)

def Local (r : Link n m) (i : Destination σ n) (j : Destination σ m) : Prop :=
  Compatible (Link.representation r) i.pulled j.pulled

variable {r : Link n m} {i : Destination σ n} {j : Destination σ m}

theorem local_iff :
    Local r i j ↔ Preserves r i j ∧ Link.HasConstantPair σ r := by
  constructor
  · intro h
    constructor
    · intro t x v y w hx hv
      rw [result_eq,result_eq]
      exact eval_related (Link.representation r) _ _ h t
        (x := (((), x), v)) (y := (((), y), w)) ⟨⟨trivial,hx⟩,hv⟩
    · intro name mem
      exact ⟨_,_, h (.call ⟨name,.nullary⟩ mem) (x := ()) (y := ()) trivial⟩
  · rintro ⟨h,seed⟩
    simp only [Preserves,result_eq] at h
    exact Link.compatible_of_programs (f := i.pulled) (g := j.pulled) h seed

theorem across :
    StackMachine.Across (Link.representation r) i.images j.images (meaning i.model) (meaning j.model)
      ↔ Preserves r i j ∧ Link.HasConstantPair σ r :=
  (StackMachine.across_iff ..).trans local_iff

def Check (r : Link n m) (i : Destination σ n) (j : Destination σ m) (p : {s // s ∈ σ}) : Prop :=
  let op := Op.call p.val p.property
  Link.Respects r p.val.arity (i.pulled op) (j.pulled op)

theorem check_iff (r : Link n m) (i : Destination σ n) (j : Destination σ m) :
    (∀ p ∈ σ.attach, Check r i j p) ↔ Local r i j := by
  constructor
  · intro h a b op x y e
    cases op with
    | call s k => exact h ⟨s,k⟩ (List.mem_attach ..) x y e
  · exact fun h p _ x y e => h (.call p.val p.property) e

instance (r : Link n m) [d : DecidableRel r] (i : Destination σ n) (j : Destination σ m)
    (p : {s // s ∈ σ}) : Decidable (Check r i j p) := by
  unfold Check
  infer_instance

instance (r : Link n m) [DecidableRel r] (i : Destination σ n) (j : Destination σ m) :
    Decidable (Local r i j) := decidable_of_iff _ (check_iff r i j)

end Destination
end Translation
end SquareKit.FiniteTheory

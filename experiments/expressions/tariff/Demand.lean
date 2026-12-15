import Tariff

namespace Fork
open FirstOrderCompiler ScopedFamily SquareKit.Author ScopedSharing StackMachine

def needed (readsArg : Bool) : Recipe → Bool
  | .seed => true
  | .pair l r => needed readsArg l || needed readsArg r
  | .body r => readsArg && needed readsArg r

theorem independent {A : Type} (f : A → A → A) (body : A → A) (x y : A)
    (constant : readsArg = false → ∀ a b, body a = body b)
    (r : Recipe) (h : needed readsArg r = false) :
    r.eval f x body = r.eval f y body := by
  induction r with
  | seed => contradiction
  | pair l r ih jh =>
    simp only [needed,Bool.or_eq_false_iff] at h
    exact congrArg₂ f (ih h.1) (jh h.2)
  | body r ih =>
    cases readsArg with
    | false => exact constant rfl _ _
    | true => exact congrArg body (ih h)

/-- Check for a constant body before requesting seed code. -/
def selectFork (w : Nat) (seed : Unit → Code n) (t : Flat n) (s : Tail) :
    Program Ops (context (ctx n)) s .base s :=
  let body := t.code
  match Term.restrict Term.forget body with
  | some b => (compileCode b s).append (finish s)
  | none =>
    let p := seed ()
    emitFork p body s (choose w p t)

theorem selected {A : Type} (f : A → A → A) (w : Nat) (seed : Unit → Code n)
    (t : Flat n) (s : Tail) (ρ : Val A (context (ctx n))) (z : Stack A s) :
    run (binaryMeaning A f) (selectFork w seed t s) (ρ,z) =
      (val f (Ordinary.localH AuthorText.user_active (seed ()) t.code) ρ,z) := by
  unfold selectFork
  dsimp only
  split
  · rename_i b eq
    rw [run_append, compileCode_correct, Ordinary.value _ AuthorText.user_activeLaw,
      ← (Term.forget_iff t.code b).mp eq]
    have e := Term.eval_rename (binaryMeaning A f) b (fun v => .there v)
      ρ (ρ,val f (seed ()) ρ) (fun _ => rfl)
    exact congrArg (fun v => (f v v,z)) e.symm
  · exact run_fork _ _ _ _ _ _ _

end Fork

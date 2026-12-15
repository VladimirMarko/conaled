import Controls
import Iteration

namespace Ordinary

open FirstOrderCompiler ScopedFamily SquareKit.Author ScopedSharing AuthorText

open Resources.FoldCompiler StackMachine.Traversal

def join (l r : Code n) : Code n := .prim (.call _ declared) (.pair l r)

def lifted (b : Code (n+1)) : Code (n+2) :=
  Term.rename (Term.liftRen (fun v => .there v)) b

/-- Keep the seed in an extra slot while interpreting the handler on open
code. Each call to the body then introduces its own argument above it. -/
def localH (h : Handler) (p : Code n) (b : Code (n+1)) : Code n :=
  .letE p (h (Code (n+1)) join (.var .here) (fun x => .letE x (lifted b)))

theorem value (h : Handler) (law : user_Natural h) (p : Code n) (b : Code (n+1))
    {A : Type} (f : A → A → A) (ρ : Val A (context (ctx n))) :
    val f (localH h p b) ρ = h A f (val f p ρ) (fun x => val f b (ρ,x)) := by
  let k := fun c : Code (n+1) => val f c (ρ,val f p ρ)
  refine law (Code (n+1)) A join f (.var .here) (val f p ρ)
    (fun x => .letE x (lifted b)) (fun x => val f b (ρ,x)) k rfl ?_ (fun _ _ => rfl)
  intro x
  refine Term.eval_rename (binaryMeaning A f) b
    (Term.liftRen (fun v => .there (b := .base) v)) (ρ,k x) ((ρ,val f p ρ),k x) ?_
  intro i v
  cases v <;> rfl

def cost (p : Code n) := bodyCost (fun _ => 1) p

theorem price (h : Handler) (law : user_Natural h) (p : Code n) (b : Code (n+1))
    {A : Type} (f : A → A → A) (s : Tail) :
    calls ((compile (StackMachine.target _ (binaryMeaning A f)) (localH h p b)).code s) =
      cost p + h Nat (fun x y => x+y+1) 0 (fun x => x + cost (lifted b)) := by
  rw [calls_compile]
  exact congrArg (cost p + ·) (law (Code (n+1)) Nat join (fun x y => x+y+1)
    (.var .here) 0 (fun x => .letE x (lifted b)) (fun x => x + cost (lifted b)) cost
    rfl (fun _ => rfl) (fun _ _ => rfl))

def fork : Handler := fun _ f s b => f (b s) (b s)

theorem law_fork : user_Natural fork := by
  intro A B f g s t b c k hs hb hf
  unfold fork
  rw [hf, hb, hs]

example (s : Tail) :
    calls ((compile (StackMachine.target _ (binaryMeaning Nat Nat.add))
      (localH fork (twice xref) double)).code s) = 4 :=
  price fork law_fork _ _ _ _

example (s : Tail) :
    calls ((compile (StackMachine.target _ (binaryMeaning Nat Nat.add))
      (localH user_active xref double)).code s) = 3 :=
  price user_active user_activeLaw _ _ _ _

def older : Code 2 := join (.var .here) (.var (.there .here))

def oldSeed : Code 1 := .var .here

example : val Nat.add (localH fork (twice oldSeed) older) (((),0,0),3) = 18 :=
  value fork law_fork _ _ _ _

theorem steps_let (p : Code n) (b : Code (n+1)) (s : Tail) :
    steps Nat.add (.letE p b) s = steps Nat.add p s + 7 + steps Nat.add b s :=
  StackMachine.instructions_letE (binaryMeaning Nat Nat.add) p b s

open StackMachine

theorem local_steps (h : Handler) (law : user_Natural h) (p : Code n) (b : Code (n+1)) (s : Tail) :
    steps Nat.add (localH h p b) s =
      steps Nat.add p s + 7 + h Nat (fun x y => x+y+8) 1 (fun x => x + 7 + steps Nat.add (lifted b) s) := by
  rw [localH, steps_let]
  refine congrArg (steps Nat.add p s + 7 + ·) (law (Code (n+1)) Nat join (fun x y => x+y+8)
    (.var .here) 1 (fun x => .letE x (lifted b)) (fun x => x + 7 + steps Nat.add (lifted b) s)
    (fun p => steps Nat.add p s) rfl (fun x => steps_let _ _ _) ?_)
  intro x y
  exact cat_steps Nat.add _ _ s

theorem steps_join (x y : Code n) (s : Tail) : steps Nat.add (join x y) s = steps Nat.add x s + steps Nat.add y s + 8 := by
  exact cat_steps Nat.add _ _ s

example (s : Tail) : steps Nat.add (localH user_active xref double) s = 19 + 2*17 := by
  have h : steps Nat.add (lifted double) s = 10 := by
    change steps Nat.add (join (n := 2) (.var .here) (.var .here)) s = 10
    rw [steps_join]
    rfl
  have hx : steps Nat.add xref s = 2 := rfl
  rw [local_steps _ user_activeLaw, h, hx]
  rfl

example (s : Tail) : steps Nat.add (localH user_active oldSeed older) s = 18 + 2*19 := by
  have h : steps Nat.add (lifted older) s = 12 := by
    change steps Nat.add (join (n := 3) (.var .here) (.var (.there (.there .here)))) s = 12
    rw [steps_join]
    rfl
  have hx : steps Nat.add oldSeed s = 1 := rfl
  rw [local_steps _ user_activeLaw, h, hx]
  rfl

example (s : Tail) : steps Nat.add (loop oldSeed older 2) s = 18 + 2*18 := by
  rw [loop_steps, older, steps_join]
  rfl

#print axioms value

#print axioms price

#print axioms local_steps

end Ordinary

import Target

namespace StreamBlocks
open Progress Progress.Sequence CounterZip FirstOrderCompiler

set_option autoImplicit false
set_option warningAsError true

variable {S T A : Type}

def sticky (p : Step S A) : Producer (Option S) A
  | none => .inr none
  | some s => match p s with
    | .inl none => .inr none
    | .inl (some (x,t)) => .inl (x,some t)
    | .inr t => .inr (some t)

theorem runs {p : Producer S A} {r : Step T A} {f : S → T}
    (h : Simulates (embed p) r f) (s : S) (k : Nat) :
    Pulls.run (sticky r) (some (f s)) k =
      Prod.map id (some ∘ f) (Pulls.run p s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : p s with
    | inl v => rcases v with ⟨x,t⟩; simp [Pulls.run, sticky, h s, embed, e, ih]
    | inr t => simpa [Pulls.run, sticky, h s, embed, e] using ih t

theorem cuts (p q : Nat) (s : Place) (ks : List Nat) :
    ks.foldl (Pulls.resume (sticky (generate p q none).step)) ([],some (pack (project s))) =
      Prod.map id (some ∘ pack ∘ project)
        (ks.foldl (Pulls.resume (program p q)) ([],s)) := by
  rw [Pulls.history, Pulls.history, runs (infinite p q), simulate]
  rfl

theorem arrival (p q n : Nat) (hp : 0 < p) (hq : 0 < q) :
    Pulls.run (sticky (generate p q none).step) (some (generate p q none).beginAt)
      (2+(p+q)*n) =
      ((List.range (n+1)).map (answer p q),some (pack (project (afterPair p q n)))) := by
  rw [init_eq, runs (infinite p q), simulate, Pulls.complete (delivers p q n hp hq)]
  rfl

end StreamBlocks

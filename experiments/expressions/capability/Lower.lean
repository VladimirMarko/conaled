import Bridge

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation
variable {S A : Type} {n : S → Nat} {P : Ty → Ty → Type} {Γ : Ctx}

def lower (h : Handler n) (f : Code P Γ → Code P Γ → Code P Γ)
    (d : Ops n (Code P Γ)) (x y : Code P Γ) (t : user_Term) :=
  fold (install h) f d x y t

theorem executes (h : Handler n) (law : Law h)
    (f : Code P Γ → Code P Γ → Code P Γ) (d : Ops n (Code P Γ))
    (x y : Code P Γ) (t : user_Term) (op : Algebra P A) (ρ : Val A (context Γ))
    (g : A → A → A) (e : Ops n A)
    (hf : ∀ x y, read op ρ (f x y) = g (read op ρ x) (read op ρ y))
    (hd : Respects d e (read op ρ))
    (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run op ((compile (StackMachine.target _ op) (lower h f d x y t)).code s)
      (ρ,z) = (fold h g e (read op ρ x) (read op ρ y) t,z) := by
  rw [StackMachine.compile_correct]
  exact congrArg (fun v => (v,z)) (transport h law f g d e (read op ρ) x y t hf hd)

/-- The binder body has been interpreted during lowering. Only concatenation and the supplied operations remain. -/
inductive Target (n : S → Nat) : Ty → Ty → Type where
  | join : Target n (.prod .base .base) .base
  | call (i : S) : Target n (inputs (n i)) .base

def supply (f : A → A → A) (d : Ops n A) : Algebra (Target n) A
  | _, _, .join, p => f p.1 p.2
  | _, _, .call i, p => d i (unpack _ p)

def calls : Ops n (Code (Target n) Γ) :=
  fun i v => .prim (.call i) (assemble _ (pack _ v))

theorem respects_calls (f : A → A → A) (d : Ops n A) (ρ : Val A (context Γ)) :
    Respects calls d (read (supply f d) ρ) := by
  intro i x y h
  change d i (unpack _ (eval (supply f d) (assemble _ (pack _ x)) ρ)) = d i y
  rw [eval_assemble, map_pack _ _ x y h, inverse]

abbrev pairCtx := [Ty.prod .base .base]

def emit (h : Handler n) (t : user_Term) : Code (Target n) pairCtx :=
  lower h (fun p q => .prim .join (.pair p q)) calls
    (.fst (.var .here)) (.snd (.var .here)) t

theorem correct (h : Handler n) (law : Law h) (f : A → A → A) (d : Ops n A)
    (x y : A) (t : user_Term) (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (supply f d)
      ((compile (StackMachine.target _ (supply f d)) (emit h t)).code s)
      (((),x,y),z) = (fold h f d x y t,z) :=
  executes (P := Target n) (Γ := pairCtx) h law (fun p q => .prim .join (.pair p q)) calls
    (.fst (.var .here)) (.snd (.var .here)) t (supply f d) ((),x,y) f d
    (fun _ _ => rfl) (respects_calls f d _) s z
end Capability

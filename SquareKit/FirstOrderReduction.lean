import SquareKit.FirstOrderEquations

/-! Record structural contractions as proofs in the existing open equational calculus. -/
namespace FirstOrderCompiler.Equation

open Term
variable {P : Ty → Ty → Type} {I : Type} {A : I → Equation P} {Γ : Ctx}
  {a b : Ty}

structure Reduction (A : I → Equation P) (t : Term P Γ a) where
  out : Term P Γ a
  proof : Proof A (equate t out)

namespace Reduction

theorem cancel (x : Term P Γ a) (v : Term P Γ b) :
    subst (single x) (rename (fun w => .there w) v) = v := by
  rw [← subst_rename_vars, subst_comp]
  exact subst_ident v

def left {x : Term P Γ a} (s : Reduction A x) (v : Term P Γ b) :
    Reduction A (.pair x v) :=
  ⟨.pair s.out v, by
    have h := one (.use x s.out (.pair (.var .here) (rename (fun w => .there w) v))) s.proof
    simp only [subst, single, cancel] at h
    exact h⟩

def right {y : Term P Γ b} (s : Reduction A y) (v : Term P Γ a) :
    Reduction A (.pair v y) :=
  ⟨.pair v s.out, by
    have h := one (.use y s.out (.pair (rename (fun w => .there w) v) (.var .here))) s.proof
    simp only [subst, single, cancel] at h
    exact h⟩

def under {x : Term P Γ a} (s : Reduction A x) (p : P a b) :
    Reduction A (.prim p x) :=
  ⟨.prim p s.out, one (.use x s.out (.prim p (.var .here))) s.proof⟩

def follow (s : Reduction A t) (r : Reduction A s.out) : Reduction A t :=
  ⟨r.out, two (.trans _ _ _) s.proof r.proof⟩

/-- Descend through a primitive argument or either component of a pair.
The final character selects let elimination, first projection or second projection. -/
def run (A : I → Equation P) :
    (path : List Char) → {a : Ty} → (t : Term P Γ a) → Option (Reduction A t)
  | ['b'], _, .letE u v => some ⟨_, zero (.beta u v)⟩
  | ['f'], _, .fst (.pair x y) => some ⟨_, zero (.fst x y)⟩
  | ['s'], _, .snd (.pair x y) => some ⟨_, zero (.snd x y)⟩
  | 'p' :: rest, _, .prim p v => (run A rest v).map (·.under p)
  | 'l' :: rest, _, .pair x y => (run A rest x).map (·.left y)
  | 'r' :: rest, _, .pair x y => (run A rest y).map (·.right x)
  | _, _, _ => none

/-- Try the outermost contraction first, then search pairs from left to right.
Stop at projections of non-pairs. -/
def path : {a : Ty} → Term P Γ a → Option (List Char)
  | _, .letE _ _ => some ['b']
  | _, .fst (.pair _ _) => some ['f']
  | _, .snd (.pair _ _) => some ['s']
  | _, .prim _ v => (path v).map ('p' :: ·)
  | _, .pair x y => (path x).map ('l' :: ·) <|> (path y).map ('r' :: ·)
  | _, _ => none

def replay (A : I → Equation P) (t : Term P Γ a) : List String → Except String (Reduction A t)
  | [] => pure ⟨t, zero (.refl t)⟩
  | token :: rest => do
    let some step := run A token.toList t | throw s!"cannot contract at {token}"
    return step.follow (← replay A step.out rest)

/-- Each contracted redex consumes one unit. The returned path list is replayable
without repeating this search. -/
def suggest (A : I → Equation P) (t : Term P Γ a) : Nat → Except String (List String)
  | 0 => if (path t).isSome then .error "more steps needed" else pure []
  | n+1 => do
    let some r := path t | return []
    let some s := run A r t | throw "invalid suggested step"
    return String.ofList r :: (← suggest A s.out n)

end Reduction
end FirstOrderCompiler.Equation

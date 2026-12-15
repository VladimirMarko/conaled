import Demand

namespace Fork
open FirstOrderCompiler ScopedSharing StackMachine StackMachine.Assembly SquareKit.Author

/-- Left operands of append in the stack-specific emitter, in addition to
the traversals internal to each call of compileCode. -/
def assembly (p : Code n) (b : Code (n+1)) : Choice → Nat
  | .inlineSeed =>
    let x := estimate (substCode p b)
    x.visits + x.size
  | .retainSeed =>
    let x := estimate p
    let y := estimate b
    x.visits + x.size + (x.size+4) + y.visits + (x.size+4+y.size)
  | .bindSeed =>
    let x := estimate (.letE p b)
    x.visits + x.size

/-- Count visits at the flat input boundary. Only analysis follows the
older paths, since construction stores typed variables directly. -/
def visits (paths : Bool) : Flat n → Nat
  | .arg => 1
  | .older v => 1 + if paths then Assembly.older v else 0
  | .input v _ => 1 + if paths then Assembly.older v else 0
  | .join l r => visits paths l + visits paths r + 1

/-- Restriction stops at the first occurrence of the newly bound slot.
The second field charges term constructors, including a pair and a
primitive for each binary operation. -/
def scan : Flat n → Bool × Nat
  | .arg => (true,1)
  | .older _ => (false,1)
  | .input _ _ => (false,2)
  | .join l r =>
    let x := scan l
    if x.1 then (true,x.2+2) else
      let y := scan r
      (y.1,x.2+y.2+2)

theorem scan_correct (t : Flat n) :
    (scan t).1 = (Term.restrict Term.forget t.code).isNone := by
  induction t with
  | arg | older => rfl
  | input _ right => cases right <;> rfl
  | join l r ih jh =>
    simp only [scan,ih,jh,Flat.code,Ordinary.join,Term.restrict]
    cases Term.restrict Term.forget l.code <;> cases Term.restrict Term.forget r.code <;> rfl

def nodes : Term Ops Γ a → Nat
  | .var _ | .unit => 1
  | .letE t u | .pair t u => nodes t + nodes u + 1
  | .fst t | .snd t | .prim _ t => nodes t + 1

/-- Extra visits relative to a fixed block with the same body.
Price uses estimate and bodyCost on the seed. -/
def discovery (p : Unit → Code n) (t : Flat n) :=
  let x := scan t
  x.2 + if x.1 then
    let seed := p ()
    visits true t + walk seed + nodes seed
  else 0

def costs (p : Code n) (t : Flat n) :=
  (visits false t, scan t, discovery (fun _ => p) t,
    [Choice.inlineSeed,.retainSeed,.bindSeed].map (assembly p t.code))

/-- Once restriction finds the bound argument, the block actually emitted
by the demand-aware selector minimizes the score over this menu. -/
theorem live_best (weight : Nat) (p : Code n) (b : Flat n) (s : Tail)
    (live : (scan b).1 = true) (c : Choice) :
    let block := selectFork weight (fun _ => p) b s
    score weight ⟨block.instructions,Traversal.calls block⟩ ≤ score weight (actual p b.code s c) := by
  rw [scan_correct] at live
  have used := Option.isNone_iff_eq_none.mp live
  unfold selectFork
  simp only [used]
  exact best weight p b s c

end Fork

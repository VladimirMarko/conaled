import Comparison
import Traversal
import Applications.Stack.PeriodicRows
import Applications.Stack.PrimitiveCalls

/-! Optional sampling of a weaving draft. A vocabulary of new unary
operations can vary independently from certificates for selected cells. -/
namespace Weaving.Sampling
open FirstOrderCompiler FirstOrderCompiler.Display
open StackMachine.PeriodicRows

inductive Extended (U : Type) : Ty → Ty → Type where
  | old : Op a b → Extended U a b
  | clip : Extended U .base .base
  | user : U → Extended U .base .base

variable {U : Type} (f : U → Nat → Nat)

def interpret : {a b : Ty} → Extended U a b → Val Nat a → Val Nat b
  | _, _, .old p => meaning p
  | _, _, .clip => fun n => min n 2
  | _, _, .user u => f u

def embed : Term Op Γ b → Term (Extended U) Γ b
  | .var v => .var v
  | .unit => .unit
  | .pair x y => .pair (embed x) (embed y)
  | .fst x => .fst (embed x)
  | .snd x => .snd (embed x)
  | .letE x y => .letE (embed x) (embed y)
  | .prim p x => .prim (.old p) (embed x)

theorem eval_embed (t : Term Op Γ b) (ρ : Val Nat (context Γ)) :
    eval (interpret f) (embed t) ρ = eval meaning t ρ := by
  induction t <;> simp only [embed, eval, interpret, *]

/-- Reuse the finite interpretation of the original author's entire grammar. -/
theorem parity (body : Count (.base :: .base :: Γ)) (ρ : Val Nat (context Γ)) (i j : Nat) :
    eval meaning body ((ρ,i), j % 2) % 2 = eval meaning body ((ρ,i), j) % 2 := by
  have h : Compiled.even (eval meaning body ((ρ, i), j % 2)) =
      Compiled.even (eval meaning body ((ρ, i), j)) := by
    rw [← Compiled.read_bit, ← Compiled.read_bit]
    unfold Compiled.readBit
    simp only [context, Compiled.encode, Compiled.even, Nat.mod_mod]
    rfl
  have eq : ∀ a b, Compiled.even a = Compiled.even b → a % 2 = b % 2 := by
    intro a b
    simp only [Compiled.even]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> decide
  exact eq _ _ h

variable {Γ Δ : Ctx} {G : Display Op Γ} {D : Display Op Δ}

def twoColumns {c : Cell (Extended U) Γ .base} (ok : Periodic (interpret f) c 1) :
    Sampler (interpret f) c := ⟨1, .clip, fun _ => rfl, ok⟩

def certificate (w : Wedge G) : Sampler (interpret f) (embed w.cells.body) :=
  twoColumns f (by
    intro ρ i j _
    rw [eval_embed, eval_embed]
    exact parity w.body ρ i j)

def store (w : Wedge G) (x : Point meaning G) (enabled : Bool) :=
  materialize (embed w.height) (embed width)
    (if enabled then some (certificate f w) else none) x.val

theorem triangular (ρ : Val Nat (context Γ)) (i : Nat) :
    eval (interpret f) (embed width) (ρ,i) = i+1 := rfl

def wrap (a : Array (Array Nat)) := a.map fun row => row.map some

theorem complete (w : Wedge G) (x : Point meaning G) (enabled : Bool) :
    (store f w x enabled).1.expand = wrap (Wedge.Target.output w x) := by
  rw [store, expand_eq _ _ _ _ (triangular f), eval_embed, Wedge.Target.output_eq, wrap]
  simp only [Array.map_ofFn, Function.comp_def, eval_embed]
  rfl

theorem after_change (w : Wedge G) (s : Map meaning D G) (x : Point meaning D)
    (enabled : Bool) :
    (store f (w.reindex s) x enabled).1.expand = wrap (Wedge.Target.output w (s.act x)) := by
  rw [complete, Wedge.Target.reindex_output]

theorem read (w : Wedge G) (x : Point meaning G) (enabled : Bool) (i j : Nat) :
    (store f w x enabled).1.read i j =
      if j < i+1 then
        if i < eval meaning w.height x.val then
          (some (eval meaning w.body ((x.val,i),j) % 2), if enabled then 4 else 3)
        else (none, 2)
      else (none, 1) := by
  rw [store, read_eq _ _ _ _ (triangular f), eval_embed, eval_embed]
  cases enabled <;> rfl

def samples (h : Nat) := StackMachine.Traversal.entries h (fun i => min (i+1) 2)

theorem samples_succ (h : Nat) : samples (h+1) = 2*h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change samples (h+1) + min (h+1+1) 2 = _
    omega

theorem stored (w : Wedge G) (x : Point meaning G) (enabled : Bool) :
    let h := eval meaning w.height x.val
    let t := (store f w x enabled).1
    t.rows.size = h ∧ StackMachine.Traversal.occupied t.rows =
      if enabled then samples h else Wedge.Target.cellsAt h := by
  dsimp only [store]
  have d := occupied (embed w.height) (embed width)
    (if enabled then some (certificate f w) else none) x.val (triangular f)
  rw [eval_embed] at d
  cases enabled <;> exact d

open StackMachine.Traversal (calls lower calls_lower)
open Resources.FoldCompiler (bodyCost)

theorem embedded_cost (u : Term Op Γ b) :
    calls (lower (interpret f) (embed u)) = bodyCost (fun _ => 1) u := by
  rw [calls_lower]
  induction u <;> simp only [embed, bodyCost, *]

theorem clip_cost (w : Wedge G) (enabled : Bool) :
    calls (lower (interpret f) (bound (embed width)
      (if enabled then some (certificate f w) else none))) =
        if enabled then 3 else 2 := by
  rw [calls_lower]
  cases enabled <;> rfl

theorem measured (w : Wedge G) (x : Point meaning G) (enabled : Bool) :
    let h := eval meaning w.height x.val
    let count := if enabled then samples h else Wedge.Target.cellsAt h
    (store f w x enabled).2 =
      bodyCost (fun _ => 1) w.height +
        (h * (if enabled then 3 else 2) + count * bodyCost (fun _ => 1) w.cells.body) := by
  dsimp only
  rw [store, price _ _ _ _ (triangular f), eval_embed, clip_cost, embedded_cost, embedded_cost]
  cases enabled <;> rfl

/-- Exact costs for the original sample under a tariff charging one unit
per stack primitive, excluding expansion and subsequent reads. -/
theorem sample_calls (h : Nat) :
    (store f sample (point (h+1)) true).2 = 3*(h+1) + (2*h+1)*3 ∧
    (store f sample (point (h+1)) false).2 = 2*(h+1) + Wedge.Target.cellsAt (h+1)*3 := by
  rw [measured, measured]
  change 0 + ((h+1)*3 + samples (h+1)*3) = _ ∧ 0 + ((h+1)*2 + Wedge.Target.cellsAt (h+1)*3) = _
  rw [samples_succ]
  omega

theorem profitable (h : Nat) :
    (store f sample (point h) true).2 < (store f sample (point h) false).2 ↔ 4 ≤ h := by
  cases h with
  | zero =>
    rw [measured, measured]
    exact (by decide : (0 < 0 ↔ 4 ≤ 0))
  | succ h =>
    rw [(sample_calls f h).1, (sample_calls f h).2]
    rcases h with _ | _ | _ | n
    · decide
    · decide
    · decide
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Wedge.Target.cells_more]
      simp only [Nat.add_assoc, Nat.reduceAdd] at ih ⊢
      omega

end Weaving.Sampling

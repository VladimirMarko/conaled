import SquareKit.RecursiveCarrierComparison

/-! Explicit closures for the existing categorical code. Code and captured
values are data; only the supplied primitive table contains host operations.
The interpreter is bounded by depth fuel, not by a source-size estimate. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.ClosureCode
open CategoricalCompiler Squares

variable {R S : Type} {Prim : Ty → Ty → Type}

/-- An arrow stores an existentially typed environment and a body, not a host
function. Captured products retain their order and every runtime component. -/
inductive Value (R : Type) (Prim : Ty → Ty → Type) : Ty → Type where
  | base : R → Value R Prim .base
  | unit : Value R Prim .unit
  | pair : Value R Prim a → Value R Prim b → Value R Prim (.prod a b)
  | inl : Value R Prim a → Value R Prim (.sum a b)
  | inr : Value R Prim b → Value R Prim (.sum a b)
  | closure : Code Prim (.prod e a) b → Value R Prim e → Value R Prim (.arr a b)

/-- Tree cells, counting a base payload as one cell. This is not bytes or
physical allocation: sharing in the host is deliberately not modeled. -/
def Value.cells : Value R Prim a → Nat
  | .base _ | .unit => 1
  | .pair x y => 1 + x.cells + y.cells
  | .inl x | .inr x => 1 + x.cells
  | .closure _ ρ => 1 + ρ.cells

def Value.decode (decode : R → S)
    (meaning : {a b : Ty} → Prim a b → Val S a → Val S b) :
    Value R Prim a → Val S a
  | .base x => decode x
  | .unit => ()
  | .pair x y => (x.decode decode meaning, y.decode decode meaning)
  | .inl x => .inl (x.decode decode meaning)
  | .inr x => .inr (x.decode decode meaning)
  | .closure body ρ => fun x => run meaning body (ρ.decode decode meaning, x)

inductive Event where
  | admin
  | create (cells : Nat)
  | apply
  | primitive (cost : Nat)
  deriving Repr, DecidableEq

/-- A trace records actual executed branches and called closure bodies. -/
inductive Trace where
  | leaf : Event → Trace
  | unary : Event → Trace → Trace
  | binary : Event → Trace → Trace → Trace
  deriving Repr, DecidableEq

def Trace.height : Trace → Nat
  | .leaf _ => 1
  | .unary _ t => t.height + 1
  | .binary _ t u => max t.height u.height + 1

def Trace.sum (f : Event → Nat) : Trace → Nat
  | .leaf e => f e
  | .unary e t => f e + t.sum f
  | .binary e t u => f e + t.sum f + u.sum f

def Trace.steps (t : Trace) := t.sum (fun _ => 1)
def Trace.creations (t : Trace) := t.sum (fun e => match e with | .create _ => 1 | _ => 0)
def Trace.applications (t : Trace) := t.sum (fun e => match e with | .apply => 1 | _ => 0)
def Trace.stored (t : Trace) := t.sum (fun e => match e with | .create n => n | _ => 0)
def Trace.primitiveCalls (t : Trace) := t.sum (fun e => match e with | .primitive _ => 1 | _ => 0)
def Trace.primitiveCost (t : Trace) := t.sum (fun e => match e with | .primitive n => n | _ => 0)

def Trace.maximum (f : Event → Nat) : Trace → Nat
  | .leaf e => f e
  | .unary e t => max (f e) (t.maximum f)
  | .binary e t u => max (f e) (max (t.maximum f) (u.maximum f))

theorem Trace.sum_le {f g : Event → Nat} (h : ∀ e, f e ≤ g e) (t : Trace) :
    t.sum f ≤ t.sum g := by
  induction t <;> simp only [sum] <;> have := h ‹Event› <;> omega

theorem Trace.event_counts (t : Trace) :
    t.creations + t.applications + t.primitiveCalls ≤ t.steps := by
  induction t with
  | leaf e => cases e <;> simp [creations, applications, primitiveCalls, steps, sum]
  | unary e t ih =>
      cases e <;> simp_all [creations, applications, primitiveCalls, steps, sum] <;> omega
  | binary e t u iht ihu =>
      cases e <;> simp_all [creations, applications, primitiveCalls, steps, sum] <;> omega

/-- Bounded cumulative storage in the declared tree-copy model. Primitive
allocation is separate and must be included in the supplied primitive tariff. -/
theorem Trace.storage_bound (t : Trace) :
    t.stored ≤ t.creations * t.maximum (fun e => match e with | .create n => n | _ => 0) := by
  induction t with
  | leaf e => cases e <;> simp [stored, creations, sum, maximum]
  | unary e t ih =>
      have h := Nat.le_max_right
        (match e with | .create n => n | _ => 0)
        (t.maximum (fun e => match e with | .create n => n | _ => 0))
      have hm := Nat.mul_le_mul_left t.creations h
      cases e <;> simp_all [stored, creations, sum, maximum, Nat.add_mul]
      omega
  | binary e t u iht ihu =>
      let m := max (match e with | .create n => n | _ => 0)
        (max (t.maximum (fun e => match e with | .create n => n | _ => 0))
          (u.maximum (fun e => match e with | .create n => n | _ => 0)))
      have ht : t.maximum (fun e => match e with | .create n => n | _ => 0) ≤ m :=
        (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
      have hu : u.maximum (fun e => match e with | .create n => n | _ => 0) ≤ m :=
        (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
      have hmt := Nat.mul_le_mul_left t.creations ht
      have hmu := Nat.mul_le_mul_left u.creations hu
      cases e <;> simp_all [m, stored, creations, sum, maximum, Nat.add_mul] <;> omega

theorem Trace.steps_bound (t : Trace) : t.steps + 1 ≤ 2 ^ t.height := by
  induction t with
  | leaf e => simp [steps, sum, height]
  | unary e t ih =>
      simp only [steps, sum, height, Nat.pow_succ] at *
      omega
  | binary e t u iht ihu =>
      have ht := Nat.pow_le_pow_right (n := 2) (by decide)
        (by omega : t.height ≤ max t.height u.height)
      have hu := Nat.pow_le_pow_right (n := 2) (by decide)
        (by omega : u.height ≤ max t.height u.height)
      simp only [steps, sum, height, Nat.pow_succ] at *
      omega

/-- Costs inside a supplied primitive are its declared tariff, independently
of the interpreter's one primitive-dispatch event. -/
structure Operations (R : Type) (Prim : Ty → Ty → Type) where
  exec : {a b : Ty} → Prim a b → Value R Prim a → Value R Prim b
  tariff : {a b : Ty} → Prim a b → Value R Prim a → Nat

def execute (P : Operations R Prim) :
    Nat → Code Prim a b → Value R Prim a → Option (Value R Prim b × Trace)
  | 0, _, _ => none
  | n + 1, code, x => match code, x with
    | .ident, x => some (x, .leaf .admin)
    | .comp g f, x => do
        let (y, t) ← execute P n f x
        let (z, u) ← execute P n g y
        pure (z, .binary .admin t u)
    | .terminal, _ => some (.unit, .leaf .admin)
    | .fst, .pair x _ => some (x, .leaf .admin)
    | .snd, .pair _ y => some (y, .leaf .admin)
    | .pair f g, x => do
        let (y, t) ← execute P n f x
        let (z, u) ← execute P n g x
        pure (.pair y z, .binary .admin t u)
    | .curry body, ρ => some (.closure body ρ, .leaf (.create ρ.cells))
    | .apply, .pair (.closure body ρ) x => do
        let (y, t) ← execute P n body (.pair ρ x)
        pure (y, .unary .apply t)
    | .inl, x => some (.inl x, .leaf .admin)
    | .inr, x => some (.inr x, .leaf .admin)
    | .copair f _, .inl x => do
        let (y, t) ← execute P n f x
        pure (y, .unary .admin t)
    | .copair _ g, .inr x => do
        let (y, t) ← execute P n g x
        pure (y, .unary .admin t)
    | .dist, .pair x (.inl y) => some (.inl (.pair x y), .leaf .admin)
    | .dist, .pair x (.inr y) => some (.inr (.pair x y), .leaf .admin)
    | .primitive p, x => some (P.exec p x, .leaf (.primitive (P.tariff p x)))

/-- Typed call-by-value operational derivations, independent of fuel. -/
inductive Executes (P : Operations R Prim) :
    Code Prim a b → Value R Prim a → Value R Prim b → Trace → Prop where
  | ident : Executes P .ident x x (.leaf .admin)
  | comp : Executes P f x y t → Executes P g y z u →
      Executes P (.comp g f) x z (.binary .admin t u)
  | terminal : Executes P .terminal x .unit (.leaf .admin)
  | fst : Executes P .fst (.pair x y) x (.leaf .admin)
  | snd : Executes P .snd (.pair x y) y (.leaf .admin)
  | pair : Executes P f x y t → Executes P g x z u →
      Executes P (.pair f g) x (.pair y z) (.binary .admin t u)
  | curry : Executes P (.curry body) ρ (.closure body ρ) (.leaf (.create ρ.cells))
  | apply : Executes P body (.pair ρ x) y t →
      Executes P .apply (.pair (.closure body ρ) x) y (.unary .apply t)
  | inl : Executes P .inl x (.inl x) (.leaf .admin)
  | inr : Executes P .inr x (.inr x) (.leaf .admin)
  | left : Executes P f x y t → Executes P (.copair f g) (.inl x) y (.unary .admin t)
  | right : Executes P g x y t → Executes P (.copair f g) (.inr x) y (.unary .admin t)
  | distLeft : Executes P .dist (.pair x (.inl y)) (.inl (.pair x y)) (.leaf .admin)
  | distRight : Executes P .dist (.pair x (.inr y)) (.inr (.pair x y)) (.leaf .admin)
  | primitive : Executes P (.primitive p) x (P.exec p x) (.leaf (.primitive (P.tariff p x)))

theorem Executes.complete {P : Operations R Prim} (h : Executes P c x y t)
    (n : Nat) (hn : t.height ≤ n) : execute P n c x = some (y, t) := by
  induction h generalizing n <;> cases n with
  | zero => simp_all [Trace.height]
  | succ n =>
    simp only [Trace.height, Nat.add_le_add_iff_right, Nat.max_le] at hn
    simp_all [execute]

theorem execute_derivation {P : Operations R Prim}
    {a b : Ty} {c : Code Prim a b} {x : Value R Prim a} {y : Value R Prim b}
    {n : Nat} {t : Trace}
    (h : execute P n c x = some (y, t)) : Executes P c x y t := by
  induction n generalizing a b c x y t with
  | zero => simp [execute] at h
  | succ n ih =>
    cases c with
    | ident => cases h; exact .ident
    | terminal => cases h; exact .terminal
    | fst => cases x with | pair x z => cases h; exact .fst
    | snd => cases x with | pair z x => cases h; exact .snd
    | curry body => cases h; exact .curry
    | inl => cases h; exact .inl
    | inr => cases h; exact .inr
    | primitive p => cases h; exact .primitive
    | comp g f =>
        simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨v, s⟩, hv, ⟨⟨w, u⟩, hw, he⟩⟩ := h
        cases he
        exact .comp (ih hv) (ih hw)
    | pair f g =>
        simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨v, s⟩, hv, ⟨⟨w, u⟩, hw, he⟩⟩ := h
        cases he
        exact .pair (ih hv) (ih hw)
    | apply =>
        cases x with
        | pair f x =>
          cases f with
          | closure body ρ =>
            simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨v, s⟩, hv, he⟩ := h
            cases he
            exact .apply (ih hv)
    | copair f g =>
        cases x with
        | inl x =>
            simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨v, s⟩, hv, he⟩ := h
            cases he
            exact .left (ih hv)
        | inr x =>
            simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨v, s⟩, hv, he⟩ := h
            cases he
            exact .right (ih hv)
    | dist =>
        cases x with
        | pair x z =>
          cases z with
          | inl z => cases h; exact .distLeft
          | inr z => cases h; exact .distRight

theorem execute_height {P : Operations R Prim}
    {a b : Ty} {c : Code Prim a b} {x : Value R Prim a} {y : Value R Prim b}
    {n : Nat} {t : Trace}
    (h : execute P n c x = some (y, t)) : t.height ≤ n := by
  induction n generalizing a b c x y t with
  | zero => simp [execute] at h
  | succ n ih =>
    cases c with
    | ident | terminal | curry | inl | inr | primitive =>
        cases h; simp [Trace.height]
    | fst => cases x; cases h; simp [Trace.height]
    | snd => cases x; cases h; simp [Trace.height]
    | comp g f | pair f g =>
        simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨v, s⟩, hv, ⟨⟨w, u⟩, hw, he⟩⟩ := h
        cases he
        simpa [Trace.height] using And.intro (ih hv) (ih hw)
    | apply =>
        cases x with
        | pair f x =>
          cases f with
          | closure body ρ =>
            simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨⟨v, s⟩, hv, he⟩ := h
            cases he
            simpa [Trace.height] using ih hv
    | copair f g =>
        cases x <;>
          simp only [execute, Option.bind_eq_bind, Option.bind_eq_some_iff] at h <;>
          obtain ⟨⟨v, s⟩, hv, he⟩ := h <;> cases he <;>
          simpa [Trace.height] using ih hv
    | dist =>
        cases x with
        | pair x z => cases z <;> cases h <;> simp [Trace.height]

theorem execute_bound {P : Operations R Prim}
    (h : execute P n c x = some (y, t)) : t.steps + 1 ≤ 2 ^ n :=
  t.steps_bound.trans (Nat.pow_le_pow_right (n := 2) (by decide) (execute_height h))

/-- Exact primitive admission retains the entire semantic function observation
at arrows. It is not an application-only primitive law. -/
def Correct (P : Operations R Prim) (decode : R → S)
    (meaning : {a b : Ty} → Prim a b → Val S a → Val S b) : Prop :=
  ∀ {a b} (p : Prim a b) x, (P.exec p x).decode decode meaning =
    meaning p (x.decode decode meaning)

theorem Executes.sound {P : Operations R Prim} {decode : R → S}
    {meaning : {a b : Ty} → Prim a b → Val S a → Val S b}
    (hp : Correct P decode meaning) (h : Executes P c x y t) :
    y.decode decode meaning = run meaning c (x.decode decode meaning) := by
  induction h <;> simp_all [Value.decode, run, distribute, Correct]

/-- Reducibility contains termination at future applications, including nested
function arguments/results. It does not replace full decoded equality. -/
def Reducible (P : Operations R Prim) : (a : Ty) → Value R Prim a → Prop
  | .base, _ => True
  | .unit, _ => True
  | .prod a b, .pair x y => Reducible P a x ∧ Reducible P b y
  | .sum a _, .inl x => Reducible P a x
  | .sum _ b, .inr x => Reducible P b x
  | .arr a b, f => ∀ x, Reducible P a x →
      ∃ y t, Executes P .apply (.pair f x) y t ∧ Reducible P b y

def Total (P : Operations R Prim) : Prop :=
  ∀ {a b} (p : Prim a b) x, Reducible P a x → Reducible P b (P.exec p x)

theorem code_total {P : Operations R Prim} (hp : Total P) (c : Code Prim a b)
    (x : Value R Prim a) (hx : Reducible P a x) :
    ∃ y t, Executes P c x y t ∧ Reducible P b y := by
  induction c with
  | ident => exact ⟨x, _, .ident, hx⟩
  | comp g f ihg ihf =>
      obtain ⟨y, t, ht, hy⟩ := ihf x hx
      obtain ⟨z, u, hu, hz⟩ := ihg y hy
      exact ⟨z, _, .comp ht hu, hz⟩
  | terminal => exact ⟨.unit, _, .terminal, trivial⟩
  | fst => cases x with | pair x y => exact ⟨x, _, .fst, hx.1⟩
  | snd => cases x with | pair x y => exact ⟨y, _, .snd, hx.2⟩
  | pair f g ihf ihg =>
      obtain ⟨y, t, ht, hy⟩ := ihf x hx
      obtain ⟨z, u, hu, hz⟩ := ihg x hx
      exact ⟨.pair y z, _, .pair ht hu, hy, hz⟩
  | curry body ih =>
      refine ⟨.closure body x, _, .curry, ?_⟩
      intro y hy
      obtain ⟨z, t, ht, hz⟩ := ih (.pair x y) ⟨hx, hy⟩
      exact ⟨z, _, .apply ht, hz⟩
  | apply => cases x with | pair f x => exact hx.1 x hx.2
  | inl => exact ⟨.inl x, _, .inl, hx⟩
  | inr => exact ⟨.inr x, _, .inr, hx⟩
  | copair f g ihf ihg =>
      cases x with
      | inl x =>
          obtain ⟨y, t, ht, hy⟩ := ihf x hx
          exact ⟨y, _, .left ht, hy⟩
      | inr x =>
          obtain ⟨y, t, ht, hy⟩ := ihg x hx
          exact ⟨y, _, .right ht, hy⟩
  | dist =>
      cases x with
      | pair x y =>
          cases y with
          | inl y => exact ⟨.inl (.pair x y), _, .distLeft, hx⟩
          | inr y => exact ⟨.inr (.pair x y), _, .distRight, hx⟩
  | primitive p => exact ⟨_, _, .primitive, hp p x hx⟩

/-- Every finite explicit value is reducible under primitive admission. Thus
the whole-source theorem does not assume termination of a particular program
or restrict its input to closed or first-order environments. -/
theorem value_reducible {P : Operations R Prim} (hp : Total P) (x : Value R Prim a) :
    Reducible P a x := by
  induction x with
  | base | unit => trivial
  | pair x y ihx ihy => exact ⟨ihx, ihy⟩
  | inl x ih | inr x ih => exact ih
  | closure body ρ ih =>
      intro x hx
      obtain ⟨y, t, ht, hy⟩ := code_total hp body (.pair ρ x) ⟨ih, hx⟩
      exact ⟨y, _, .apply ht, hy⟩

/-- Simulation for every existing source term, context and explicit environment,
with eventual successful operational execution and full decoded equality. -/
theorem compile_simulation {P : Operations R Prim} {decode : R → S}
    {meaning : {a b : Ty} → Prim a b → Val S a → Val S b}
    (hc : Correct P decode meaning) (ht : Total P) (t : Term Prim Γ a)
    (ρ : Value R Prim (context Γ)) :
    ∃ y tr, (∀ n, tr.height ≤ n →
      execute P n (compile (rawTarget Prim) t) ρ = some (y, tr)) ∧
      y.decode decode meaning = eval meaning t (ρ.decode decode meaning) := by
  obtain ⟨y, tr, h, _⟩ := code_total ht (compile (rawTarget Prim) t) ρ (value_reducible ht ρ)
  exact ⟨y, tr, h.complete, (h.sound hc).trans (compile_sound _ (rawSound meaning) t _)⟩

theorem compile_correct {P : Operations R Prim} {decode : R → S}
    {meaning : {a b : Ty} → Prim a b → Val S a → Val S b}
    (hc : Correct P decode meaning) (t : Term Prim Γ a)
    (h : execute P n (compile (rawTarget Prim) t) ρ = some (y, tr)) :
    y.decode decode meaning = eval meaning t (ρ.decode decode meaning) :=
  ((execute_derivation h).sound hc).trans (compile_sound _ (rawSound meaning) t _)

/-- The recursive comparison from #796 supplies the old/new bridge. This
conclusion retains complete decoded equality, including off-image semantics.
It makes no claim of selected runtime equality between different targets. -/
theorem compare_old {base : Rep} {P : Operations base.R Prim}
    {meaning : {a b : Ty} → Prim a b → Val base.S a → Val base.S b}
    (hc : Correct P base.decode meaning)
    (Q : SquareCompiler.PrimitiveImpl base Prim meaning)
    (bridge : RecursiveCarrierComparison.PrimitiveBridge Q)
    (t : Term Prim Γ a) (ρ : Value base.R Prim (context Γ))
    {y : Value base.R Prim a} {tr : Trace} {n : Nat}
    (σ : (SquareCompiler.encoding base (context Γ)).R)
    (hρ : ρ.decode base.decode meaning = (SquareCompiler.encoding base (context Γ)).decode σ)
    (h : execute P n (compile (rawTarget Prim) t) ρ = some (y, tr)) :
    y.decode base.decode meaning =
      (ExecutableSquareCompiler.encoding base a).decode
        ((ExecutableSquareCompiler.compileRealization base
          (RecursiveCarrierComparison.bridgePrimitives Q bridge) t).value
          (RecursiveCarrierComparison.forward base (context Γ) σ)) := by
  rw [RecursiveCarrierComparison.compile_forward, RecursiveCarrierComparison.decode_forward]
  exact (compile_correct hc t h).trans
    ((congrArg (eval meaning t) hρ).trans (SquareCompiler.compile_commutes base Q t σ).symm)

/-- Inspectable tree notation, deliberately not a serialization format. -/
def inspectCode (primitive : {a b : Ty} → Prim a b → String) : Code Prim a b → String
  | .ident => "id"
  | .comp g f => s!"comp({inspectCode primitive g},{inspectCode primitive f})"
  | .terminal => "unit"
  | .fst => "fst"
  | .snd => "snd"
  | .pair f g => s!"pair({inspectCode primitive f},{inspectCode primitive g})"
  | .curry f => s!"curry({inspectCode primitive f})"
  | .apply => "apply"
  | .inl => "inl"
  | .inr => "inr"
  | .copair f g => s!"case({inspectCode primitive f},{inspectCode primitive g})"
  | .dist => "dist"
  | .primitive p => s!"primitive({primitive p})"

def Value.inspect (base : R → String) (primitive : {a b : Ty} → Prim a b → String) :
    Value R Prim a → String
  | .base x => base x
  | .unit => "()"
  | .pair x y => s!"({x.inspect base primitive},{y.inspect base primitive})"
  | .inl x => s!"inl({x.inspect base primitive})"
  | .inr x => s!"inr({x.inspect base primitive})"
  | .closure body ρ => s!"closure[env={ρ.inspect base primitive};body={inspectCode primitive body}]"

end SquareKit.ClosureCode

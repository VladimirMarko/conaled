import Delivery
import Applications.GuardedStreams.Measured

/-! Source work of unfused historical evaluation and direct coalgebra stepping.
Counts ignore proof erasure, constant size headers other than setup, and
machine representations. -/

set_option autoImplicit false
set_option warningAsError true

namespace Feedback.Accounting
open SquareKit.GuardedStreamCompiler SquareKit.GuardedStreamCompiler.Execution
open Resources

/-- Setups, syntax visits, primitive calls, list cells read and list cells built. -/
abbrev Cost := Nat × Nat × Nat × Nat × Nat
abbrev Counted (A : Type) := Measured A Cost

variable {A : Type}

def visit {B : Type} (c : Counted B) : Counted B :=
  Resources.bind ((), ((0,1,0,0,0) : Cost)) (fun _ => c)

def price (seed : A) (xs : List A) (len : Nat) : Code A → Nat → Counted A
  | .recur, i => (history seed xs i, (0,1,0,min len (i+1),0))
  | .param p, _ => Empty.elim p
  | .ref s, i => (s i, (0,1,1,0,0))
  | .delay a _, 0 => (a, (0,1,1,0,0))
  | .delay _ t, n+1 => visit (price seed xs len t n)
  | .app f t, n =>
    Resources.bind (price seed xs len t n) fun x => (f x, (0,1,1,0,0))
  | .zip f t u, n =>
    Resources.bind (price seed xs len t n) fun x =>
      Resources.bind (price seed xs len u n) fun y => (f x y, (0,1,1,0,0))

theorem price_value (seed : A) (xs : List A) (len : Nat) (t : Code A) (n : Nat) :
    (price seed xs len t n).1 = (operations A).eval t (history seed xs) n := by
  induction t generalizing n with
  | param p => exact Empty.elim p
  | recur | ref => rfl
  | delay a t ih => cases n <;> simp [price, visit, Resources.bind, ih, eval, operations]
  | app f t ih => simp [price, Resources.bind, ih, eval, operations]
  | zip f t u ih jh => simp [price, Resources.bind, ih, jh, eval, operations]

end Feedback.Accounting

namespace Feedback.Accounting
open SquareKit.GuardedStreamCompiler SquareKit.GuardedStreamCompiler.Execution

variable {A : Type}

def size (xs : List A) : Counted Nat :=
  let k := xs.length
  (k, (0,0,0,k,0))

def tick (t : Code A) (seed : A) (xs : List A) : Counted (A × List A) :=
  Resources.bind (size xs) fun k =>
  Resources.bind (price seed xs k t k) fun a =>
    ((a, xs ++ [a]), (0,0,0,k,k+1))

theorem tick_value (t : Code A) (seed : A) (xs : List A) :
    (tick t seed xs).1 = (operations A).step t seed xs := by
  simp only [tick, Resources.bind_value, price_value, size, step]

def extend (t : Code A) (seed : A) : Nat → List A → Counted (List A)
  | 0, xs => Resources.pure xs
  | k+1, xs => Resources.bind (tick t seed xs) fun p => extend t seed k p.2

theorem extend_value (t : Code A) (seed : A) (n : Nat) (xs : List A) :
    (extend t seed n xs).1 = Progress.advance ((operations A).step t seed) xs n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih => rw [extend, Resources.bind_value, tick_value, ih, Progress.advance]

def keep (t : Code A) (seed : A) (n : Nat) (xs : List A) : Counted (List A × List A) :=
  Resources.bind (size xs) fun m =>
  Resources.bind (extend t seed (n-m) xs) fun ys =>
    ((ys.take n, ys), (0,0,0,n,n))

theorem keep_value (t : Code A) (seed : A) (n : Nat) (xs : List A) :
    (keep t seed n xs).1 = request t seed n xs := by
  simp only [keep, Resources.bind_value, extend_value, size, request]

/-- Materialize one emitted list, sharing each step between its two projections. -/
def compact (c : Progress.Coalgebra A A) : Nat → A → Counted (List A)
  | 0, _ => Resources.pure []
  | n+1, s =>
    let p := c s
    Resources.bind (compact c n p.2) fun ys => (p.1 :: ys, (0,0,1,0,1))

theorem compact_value (c : Progress.Coalgebra A A) (n : Nat) (s : A) :
    (compact c n s).1 = Progress.unfold c s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [compact, Resources.bind_value, ih, Progress.unfold]

def fresh (t : Code A) (seed : A) : Nat → List A → Counted (List A)
  | 0, _ => Resources.pure []
  | n+1, xs =>
    Resources.bind (tick t seed xs) fun p =>
    Resources.bind (fresh t seed n p.2) fun ys =>
      (p.1 :: ys, (0,0,0,0,1))

theorem fresh_value (t : Code A) (seed : A) (n : Nat) (xs : List A) :
    (fresh t seed n xs).1 = Progress.unfold ((operations A).step t seed) xs n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [fresh, Resources.bind_value, tick_value, ih, Progress.unfold]

end Feedback.Accounting

namespace Feedback.Accounting
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler
variable {A : Type}

/-- Each setup establishes the initial state for one installation of a service. -/
def setup (x : A) : Counted A := (x, (1,0,0,0,0))

variable {B : Type}
def restart (init : A) (run : Nat → A → Counted (List B)) (n : Nat) (_ : Unit) :
    Counted (List B × Unit) :=
  Resources.bind (setup init) fun x =>
  Resources.bind (run n x) fun ys => Resources.pure (ys, ())

def serve (run : Nat → A → Counted (List B × A)) :
    List Nat → A → Counted (List (List B) × A)
  | [], x => Resources.pure ([], x)
  | n::ns, x =>
    Resources.bind (run n x) fun p =>
    Resources.bind (serve run ns p.2) fun q => Resources.pure (p.1 :: q.1, q.2)

def load (t : Code A) (seed : A) (ns : List Nat) :=
  Resources.bind (setup []) (serve (keep t seed) ns)

theorem repeated {B : Type} (init : A) (run : Nat → A → Counted (List B)) (ns : List Nat) :
    (serve (restart init run) ns ()).1 = (ns.map fun n => (run n init).1, ()) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [serve, restart, Resources.bind_value, setup, Resources.pure, List.map_cons] at *
    rw [ih]

theorem history (t : Code A) (g : guarded t = true) (seed : A)
    (s : Stream A) (eq : result t g seed = s) (ns : List Nat) (m : Nat) :
    (serve (keep t seed) ns ((List.range m).map s)).1 =
      (ns.map (fun n => (List.range n).map s), (List.range (ns.foldl max m)).map s) := by
  induction ns generalizing m with
  | nil => rfl
  | cons n ns ih =>
    simp only [serve, Resources.bind_value, keep_value, request_exact t g seed s eq, ih,
      List.map_cons, List.foldl_cons, Resources.pure]

theorem saved (t : Code A) (g : guarded t = true) (seed : A)
    (s : Stream A) (eq : result t g seed = s) (ns : List Nat) :
    (load t seed ns).1 = (ns.map (emit t seed), (List.range (ns.foldl max 0)).map s) := by
  have h := history t g seed s eq ns 0
  rw [show emit t seed = fun n => (List.range n).map s from funext (emit_correct t g seed s eq)]
  exact h

end Feedback.Accounting

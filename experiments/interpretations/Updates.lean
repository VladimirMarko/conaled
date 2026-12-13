import Std

/-! User-defined state updates, observations and changes of interpretation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Updates

structure Algebra (G A : Type) where
  stop : A
  step : G → A → A

variable {G A B : Type}

def run (alg : Algebra G A) : List G → A
  | [] => alg.stop
  | g :: rest => alg.step g (run alg rest)

theorem unique (alg : Algebra G A) (f : List G → A)
    (nil : f [] = alg.stop) (cons : ∀ g p, f (g :: p) = alg.step g (f p)) :
    f = run alg := by
  funext p
  induction p with
  | nil => exact nil
  | cons g p ih => exact (cons g p).trans (congrArg (alg.step g) ih)

theorem fusion (a : Algebra G A) (b : Algebra G B) (f : A → B)
    (nil : f a.stop = b.stop) (cons : ∀ g x, f (a.step g x) = b.step g (f x)) :
    f ∘ run a = run b :=
  unique b _ nil (fun g p => cons g (run a p))

abbrev Action (E : Type) := Nat → Nat × List E

def skip : Action A := fun n => (n, [])

def seq (x y : Action A) : Action A := fun n =>
  let (m, l) := x n
  let (k, r) := y m
  (k, l ++ r)

theorem skip_seq (x : Action A) : seq skip x = x := rfl

theorem seq_skip (x : Action A) : seq x skip = x := by
  funext n
  simp only [seq, skip, List.append_nil]

theorem seq_assoc (x y z : Action A) : seq (seq x y) z = seq x (seq y z) := by
  funext n
  simp only [seq, List.append_assoc]

def actions (atom : G → Action A) : Algebra G (Action A) := ⟨skip, fun g => seq (atom g)⟩

theorem run_append (atom : G → Action A) (p q : List G) :
    run (actions atom) (p ++ q) = seq (run (actions atom) p) (run (actions atom) q) := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    change seq (atom g) (run (actions atom) (p ++ q)) = _
    rw [ih]
    exact (seq_assoc (atom g) (run (actions atom) p) (run (actions atom) q)).symm

structure Update where
  policy : Bool
  change : Nat → Nat

def record (g : Update) : Action (Bool × Nat) := fun n =>
  let m := g.change n
  (m, [(g.policy, m)])

def source := actions record

def inc (b : Bool) : Update := ⟨b, Nat.succ⟩
def twice : Update := ⟨false, fun n => 2*n⟩
def exampleProgram (b : Bool) := [inc b, twice]

#guard run source (exampleProgram true) 3 == (8, [(true, 4), (false, 8)])
#guard run source [twice, inc true] 3 == (7, [(false, 6), (true, 7)])

def observe (f : A → B) (x : Action A) : Action B := fun n =>
  ((x n).1, (x n).2.map f)

theorem observe_seq (f : A → B) (x y : Action A) :
    observe f (seq x y) = seq (observe f x) (observe f y) := by
  funext n
  simp only [observe, seq, List.map_append]

def plain := actions (fun g : Update => fun n => (g.change n, [g.change n]))

theorem erase_run : observe Prod.snd ∘ run source = run plain :=
  fusion source plain (observe Prod.snd) rfl (fun g x => observe_seq Prod.snd (record g) x)

theorem state (p : List Update) (n : Nat) :
    (run source p n).1 = (run plain p n).1 :=
  congrArg (fun f => (f p n).1) erase_run

#guard run plain (exampleProgram true) 3 == (8, [4, 8])

theorem no_recovery : ¬ ∃ recover : Action Nat → Action (Bool × Nat),
    ∀ p, recover (run plain p) = run source p := by
  rintro ⟨recover, h⟩
  have same : run plain (exampleProgram false) = run plain (exampleProgram true) := rfl
  have eq := (h _).symm.trans ((congrArg recover same).trans (h _))
  have impossible : false = true := congrArg (fun x => ((x 3).2.headD (false, 0)).1) eq
  exact Bool.false_ne_true impossible

/-- Direct construction indexed by the exact trace-producing function. -/
def Implementation (x : Action (Bool × Nat)) :=
  { y : Action Nat // observe Prod.snd x = y }

def atom (g : Update) : Implementation (record g) := ⟨fun n => (g.change n, [g.change n]), rfl⟩

def compose {x y : Action (Bool × Nat)} (i : Implementation x) (j : Implementation y) :
    Implementation (seq x y) :=
  ⟨seq i.val j.val, (observe_seq Prod.snd x y).trans (congr (congrArg seq i.property) j.property)⟩

def direct (b : Bool) : Implementation (seq (record (inc b)) (record twice)) :=
  compose (atom (inc b)) (atom twice)

example (b : Bool) : (direct b).val = run plain (exampleProgram b) := rfl

-- The signature is open to new state transitions. The observer counts
-- instructions without evaluating a state transition.
def reset : Update := ⟨true, fun _ => 0⟩
def count : Algebra Update Nat := ⟨0, fun _ n => n+1⟩

theorem event_count (p : List Update) (n : Nat) :
    (run source p n).2.length = run count p := by
  induction p generalizing n with
  | nil => rfl
  | cons g p ih => exact congrArg Nat.succ (ih (g.change n))

#guard run count [inc true, twice, reset] == 3
#guard run source [inc true, twice, reset] 3 == (0, [(true, 4), (false, 8), (true, 0)])

/-- Replace recursive traversal in the evaluator by composing eliminators. -/
def Encoded (G : Type) := (A : Type) → Algebra G A → A

def stop : Encoded G := fun _ alg => alg.stop
def emit (g : G) (p : Encoded G) : Encoded G := fun A alg => alg.step g (p A alg)

def encode : List G → Encoded G
  | [] => stop
  | g :: p => emit g (encode p)

theorem encoded_run (alg : Algebra G A) :
    (fun p => encode p A alg) = run alg :=
  unique alg _ rfl (fun _ _ => rfl)

def written (b : Bool) : Encoded Update := emit (inc b) (emit twice stop)

theorem same_observations (alg : Algebra Update A) (b : Bool) :
    written b A alg = run alg (exampleProgram b) :=
  congrFun (encoded_run alg) (exampleProgram b)

#eval written true _ source 3
#eval written true _ plain 3
#eval written true _ count
#print axioms erase_run
#print axioms no_recovery
#print axioms same_observations
end Updates

import Applications.Sequences.AbstractFIFO
import Examples.JointExecution
import SquareKit.BoundedRefinement

/-! A signed accounting client with an interruptible two-list implementation.
Only the observation and the proof inspect the full queue. -/
namespace Examples.InterruptibleFIFO
open PartialLoop SelectedFixedPoint Sequences
open AbstractFIFO hiding run
open SquareKit.GuardedStreams
variable {Q : Type}

abbrev Policy := Int → Option Int
abbrev Raw := List Int × Int

def earn (p : Policy) : Raw → Int ⊕ Raw
  | ([], a) => .inl a
  | (x :: xs, a) =>
    match p x with
    | none => .inr (xs, a+x)
    | some y => .inr (xs ++ [y], a+x)

def credit (o : Ops Int Q) (p : Policy) (s : Q × Int) : Int ⊕ (Q × Int) :=
  match o.head s.1 with
  | none => .inl s.2
  | some x =>
    match p x with
    | none => .inr (o.tail s.1, s.2)
    | some y => .inr (o.snoc y (o.tail s.1), s.2+y)

def decode (view : Q → List Int) (s : Q × Int) : Raw :=
  (view s.1, s.2 - (view s.1).sum)

/-- Consume only the FIFO simulation and the graph property on related
states. No assumption about the policy, credit or unrepresented states. -/
theorem accounting {o : Ops Int Q} {rel : Q → List Int → Prop}
    (h : Simulation o (lists Int) rel) (view : Q → List Int)
    (sound : ∀ q xs, rel q xs → view q = xs) (p : Policy)
    (q : Q) (c : Int) (valid : rel q (view q)) :
    Sum.map id (decode view) (credit o p (q,c)) = earn p (decode view (q,c)) := by
  have head : o.head q = (view q).head? := h.head _ _ valid
  have tail : view (o.tail q) = (view q).tail := sound _ _ (h.tail _ _ valid)
  have push (y) : view (o.snoc y (o.tail q)) = (view q).tail ++ [y] :=
    sound _ _ (h.snoc y _ _ (h.tail _ _ valid))
  cases e : view q with
  | nil => simp [credit, decode, earn, head, e]
  | cons x xs =>
    cases hp : p x <;>
      simp [credit, decode, earn, head, tail, push, e, hp, List.sum_append] <;> omega

theorem symmetric_accounting (p : Policy) (q : Symmetric.SymList Int) (c : Int)
    (valid : Symmetric.Inv q) :
    Sum.map id (decode Symmetric.fromSL) (credit (symmetric Int) p (q,c)) =
      earn p (decode Symmetric.fromSL (q,c)) :=
  accounting (symmetric_correct Int) _ (fun _ _ h => h.2) p q c ⟨valid,rfl⟩

abbrev packed := credit (lists Int)

theorem list_accounting (p : Policy) (s : Raw) :
    Sum.map id (decode id) (packed p s) = earn p (decode id s) :=
  accounting (lists_correct Int) id (fun _ _ h => h) p s.1 s.2 rfl

def program (step : Q → Int ⊕ Q) : Body Q Int Q :=
  .branch step (.done id) (.jump id)

theorem decision (step : Q → Int ⊕ Q) (s : Q) :
    denote (program step) s = step s := by
  simp only [program, denote]
  cases step s <;> rfl

theorem atomic (p : Policy) :
    BoundedRefinement (program (packed p)) (program (earn p)) (decode id) (fun _ => 0) 1 := by
  intro t n
  refine ⟨n, le_rfl, ?_, by simp⟩
  symm
  apply transport
  intro s
  rw [decision, decision, list_accounting]

inductive State where
  | ready (front rear : List Int) (cash : Int)
  | rotate (todo acc : List Int) (cash : Int)
  deriving Repr, DecidableEq

open State

def flatten : State → Raw
  | ready front rear c => (front ++ rear.reverse, c)
  | rotate todo acc c => (todo.reverse ++ acc, c)

def debt : State → Nat
  | ready _ [] _ => 0
  | ready _ (_ :: xs) _ => xs.length + 3
  | rotate todo _ _ => todo.length + 1

def transfer (p : Policy) : State → Int ⊕ State
  | ready [] [] c => .inl c
  | ready [] (x :: xs) c => .inr (rotate (x :: xs) [] c)
  | ready (x :: xs) rear c =>
    match p x with
    | none => .inr (ready xs rear c)
    | some y => .inr (ready xs (y :: rear) (c+y))
  | rotate (x :: xs) acc c => .inr (rotate xs (x :: acc) c)
  | rotate [] acc c => .inr (ready acc [] c)

theorem rotation (p : Policy) :
    BoundedRefinement (program (transfer p)) (program (packed p)) flatten debt 4 := by
  apply BoundedRefinement.of_step
  intro t
  rw [decision]
  cases t with
  | rotate todo acc c =>
    refine ⟨0, by decide, ?_, ?_⟩ <;>
      cases todo <;> simp [transfer, flatten, run, debt, List.append_assoc, Nat.add_comm]
  | ready front rear c =>
    cases front with
    | nil =>
      cases rear with
      | nil => exact ⟨1, le_rfl, rfl, by simp [transfer]⟩
      | cons x xs =>
        exact ⟨0, by decide, by simp [transfer, flatten, run],
          by simp [transfer, debt]; omega⟩
    | cons x xs =>
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [tick _ 0, decision]
        cases e : p x <;>
          simp [transfer, flatten, packed, credit, lists, e, run, List.append_assoc]
      · cases rear <;> cases e : p x <;> simp [transfer, e, debt] <;> omega

def readState := decode id ∘ flatten

theorem refinement (p : Policy) :
    BoundedRefinement (program (transfer p)) (program (earn p)) readState debt 4 := by
  simpa [readState] using (rotation p).comp (atomic p)

/-- The worker's relay spends a tick after each jump. -/
def relayDebt (z : Bool × Q) : Nat := if z.1 then 0 else 1

theorem relay {A : Type} (b : Body Q A Q) :
    BoundedRefinement (JointExecution.joint b) b Prod.snd relayDebt 2 := by
  apply BoundedRefinement.of_step
  rintro ⟨w,s⟩
  cases w with
  | false => exact ⟨0, by decide, rfl, by simp [JointExecution.joint, denote, relayDebt]⟩
  | true =>
    change Accounts b Prod.snd relayDebt 2 (true,s) 1 (denote (JointExecution.redirect b) s)
    rw [JointExecution.redirect_correct]
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [tick _ 0]
      cases denote b s <;> rfl
    · cases denote b s <;> simp [relayDebt]

theorem scheduled (p : Policy) (s : State) (n : Nat) (x : Int)
    (done : run (program (earn p)) n (.inr (readState s)) = .inl x) :
    run (JointExecution.joint (program (transfer p))) (2 * debt s + 8*n)
      (.inr (true,s)) = .inl x := by
  have h := (relay _).comp (refinement p)
  simpa [relayDebt] using h.deadline (by decide) (true,s) n x done

theorem pause (p : Policy) (s : State) (ns : List Nat) :
    Accounts (program (earn p)) readState debt 4 s ns.sum
      (ns.foldl (fun z n => run (program (transfer p)) n z) (.inr s)) :=
  (refinement p).sessions s ns

theorem next_action (p : Policy) (s u : State)
    (pending : run (program (transfer p)) (debt s + 1) (.inr s) = .inr u) :
    ∃ m ≤ debt s + 1, 0 < m ∧
      run (program (earn p)) m (.inr (readState s)) = .inr (readState u) :=
  (refinement p).progress s u _ pending (Nat.lt_succ_self _)

/-- Finish exactly the outstanding transfers and the phase change. -/
theorem finish_rotation (p : Policy) (todo acc : List Int) (c : Int) :
    run (program (transfer p)) (todo.length + 1) (.inr (rotate todo acc c)) =
      .inr (ready (todo.reverse ++ acc) [] c) := by
  induction todo generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, tick, decision]
    simpa [transfer, List.append_assoc] using ih (x :: acc)

theorem requeue (x : Int) :
    x ∉ solution (operator (denote (program (transfer some)))) (ready [0] [] 0) := by
  rw [(refinement some).selected (by decide), adequate]
  have loop (n : Nat) : run (program (earn some)) n (.inr ([0],0)) = .inr ([0],0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tick]; exact ih
  rintro ⟨n,h⟩
  change run _ n (.inr ([0],0)) = _ at h
  rw [loop] at h
  contradiction

/-- Observe a loop at physical time, keeping delivered values fixed. -/
def trace (step : Q → Int ⊕ Q) (s : Q) : Clock (Int ⊕ Q) :=
  ⟨.inr s, run (program step) 1⟩

theorem snapshot (p : Policy) (s : State) (n : Nat) :
    let t := trace (transfer p) s
    run (Clock.advance t.next) (n+1) (.inr (n,t.seed)) =
      .inl (solve t.eqn t.seed n) ∧
    solve t.eqn t.seed n = run (program (transfer p)) n (.inr s) := by
  intro t
  refine ⟨t.at_tick n, ?_⟩
  have e := t.at_tick n
  rw [Clock.advance_correct] at e
  exact (Sum.inl.inj e).symm.trans (by simp [t, trace, run])

/-- Credit and earnings are synchronous. Rotation needs the weaker schedule. -/
theorem synchronous (p : Policy) (s : Raw) :
    let t := trace (packed p) s
    let u := trace (earn p) (decode id s)
    Sum.map id (decode id) ∘ solve t.eqn t.seed = solve u.eqn u.seed := by
  intro t u
  apply Clock.map t u _ rfl
  intro z
  cases z with
  | inl x => simp [t, u, trace]
  | inr v =>
    change Sum.map id (decode id) (run _ (0+1) (.inr v)) =
      run (program (earn p)) (0+1) (.inr (decode id v))
    rw [tick, tick, decision, decision]
    exact list_accounting p v

def examplePolicy (x : Int) : Option Int := if x == 2 then some 3 else none
def start := ready [] [5,2] 7

example : run (program (transfer examplePolicy)) 2 (.inr start) =
    .inr (rotate [2] [5] 7) := rfl

example : readState (rotate [2] [5] 7) = ([2,5],0) ∧
    readState (rotate [2] [] 7) = ([2],5) := ⟨rfl,rfl⟩

example : Sum.map id readState (run (program (transfer examplePolicy)) 1 (.inr start)) ≠
    run (program (earn examplePolicy)) 1 (.inr (readState start)) := by decide

example : [2,0,1,2,3,2,1].foldl (fun z n => run (program (transfer examplePolicy)) n z)
    (.inr start) = .inl 10 := by
  rw [cuts]
  rfl

example : run (JointExecution.joint (program (transfer examplePolicy))) (2*debt start + 8*4)
    (.inr (true,start)) = .inl 10 :=
  scheduled examplePolicy start 4 10 rfl

example : solve (trace (transfer examplePolicy) start).eqn (.inr start) 2 =
    .inr (rotate [2] [5] 7) :=
  (snapshot examplePolicy start 2).2.trans rfl

example : run (program (transfer examplePolicy)) 11 (.inr start) = .inl 10 ∧
    run (program (transfer examplePolicy)) 10 (.inr start) = .inr (ready [] [] 10) :=
  ⟨rfl,rfl⟩

example : run (program (transfer examplePolicy)) 3 (.inr (rotate [-2] [5] 3)) =
    .inr (ready [5] [] 3) ∧ readState (ready [5] [] 3) = ([5],-2) := ⟨rfl,rfl⟩

end Examples.InterruptibleFIFO

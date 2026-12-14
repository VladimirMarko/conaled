import Applications.Sequences.OccurrenceCursor

/-! A different model of the existing command and rotation primitives.
The simulated queue carries no tags. The fixed source token in the
relation links every surviving selection to the original input. -/
namespace Sequences.AbstractFIFO.Occurrence
open CategoricalCompiler
variable {α Q : Type}

structure State (Q : Type) where
  queue : Q
  status : Status

def Related (rel : Q → List α → Prop) (token : Option α) (r : State Q) (m : Marked α) :=
  rel r.queue m.values ∧ Tracks token r.status m

def command (a : Ops α Q) : Command α → State Q → State Q
  | .delete, r => ⟨a.tail r.queue, r.status.drop⟩
  | .enqueue x, r => ⟨a.snoc x r.queue, r.status⟩

def turn (a : Ops α Q) (size : Q → Nat) (r : State Q) : State Q :=
  ⟨Extension.rotate a r.queue, r.status.turn (size r.queue)⟩

def meaning : {s t : Ty} → Extension.Prim α s t → Val (Marked α) s → Val (Marked α) t
  | _, _, .inl (.command .delete) => Marked.drop
  | _, _, .inl (.command (.enqueue x)) => fun m => m.push x
  | _, _, .inr .rotate => Marked.turn

variable (a : Ops α Q) {rel : Q → List α → Prop} {size : Q → Nat}
    (sim : Simulation a (lists α) rel) (sizeLaw : CursorExtension.Admissible rel size)
    (token : Option α)

def primitives :
    STLCRelations.Primitives ⟨State Q, Marked α, Related rel token⟩
      (Extension.Prim α) meaning where
  impl p := match p with
    | .inl (.command c) => command a c
    | .inr .rotate => turn a size
  correct p := by
    cases p with
    | inl p =>
      cases p with
      | command c =>
        cases c with
        | delete =>
          intro r m h
          change Related rel token (command a .delete r) m.drop
          refine ⟨?_, h.2.drop⟩
          rw [Marked.drop_values]
          exact sim.tail _ _ h.1
        | enqueue x =>
          intro r m h
          change Related rel token (command a (.enqueue x) r) (m.push x)
          refine ⟨?_, h.2.push x⟩
          rw [Marked.push_values]
          exact sim.snoc x _ _ h.1
    | inr p =>
      cases p
      intro r m h
      change Related rel token (turn a size r) m.turn
      constructor
      · rw [Marked.turn_values]
        exact Extension.rotate_related sim h.1
      · change Tracks token (r.status.turn (size r.queue)) m.turn
        rw [sizeLaw _ _ h.1, Marked.values, List.length_map]
        exact h.2.turn

def execute (t : CursorExtension.Program α) (r : State Q) : State Q :=
  (compile (STLCRelations.target _ (primitives a sim sizeLaw token)) t).impl ((),r)

def reference (t : CursorExtension.Program α) (m : Marked α) : Marked α :=
  eval meaning t ((),m)

theorem preserves (t : CursorExtension.Program α) {r : State Q} {m : Marked α}
    (h : Related rel token r m) :
    Related rel token (execute a sim sizeLaw token t r) (reference t m) :=
  STLCRelations.compile_preserves _ (primitives a sim sizeLaw token) t
    (r := ((),r)) (s := ((),m)) (show True ∧ Related rel token r m from ⟨trivial,h⟩)

/-- Save the head and one bit before deletion. Append by the usual
command. A marked head resumes at the previous tail's end. -/
def expanded (size : Q → Nat) (r : State Q) : State Q :=
  match a.head r.queue with
  | none => r
  | some x =>
    let selected := r.status == Status.live 0
    let rest := command a .delete r
    let out := command a (.enqueue x) rest
    if selected then ⟨out.queue, .live (size rest.queue)⟩ else out

include sim sizeLaw in
theorem expanded_eq {r : State Q} {m : Marked α} (h : Related rel token r m) :
    expanded a size r = turn a size r := by
  have old := sim.head _ _ h.1
  have len := sizeLaw _ _ h.1
  have shorter := sizeLaw _ _ (sim.tail _ _ h.1)
  rcases r with ⟨q,s⟩
  unfold expanded turn Extension.rotate
  dsimp only
  rw [old]
  cases he : m.values with
  | nil =>
    have no : ∀ i, s ≠ .live i := by
      intro i hi
      have ht := h.2
      change Tracks token s m at ht
      rw [hi] at ht
      obtain ⟨pre, x, post, _, _, _, e, _⟩ := ht.occurrence
      simp [he] at e
    cases hs : s with
    | live i => exact (no i hs).elim
    | deleted | boundary => rfl
  | cons x xs =>
    rw [he] at len shorter
    rw [len]
    cases hs : s with
    | live i =>
      cases i with
      | zero =>
        change State.mk _ (.live (size (a.tail q))) = _
        rw [shorter]
        rfl
      | succ => rfl
    | deleted | boundary => rfl

/-- Saving the head value alone cannot distinguish an already deleted
selection from an occurrence in transit. Both input states can arise:
start on a singleton, or delete the first of two equal items. -/
theorem no_restore (x : α) (restore : α → State (List α) → State (List α))
    (ok : ∀ (s : Status) (m : Marked α), Related Eq (some x) ⟨[x],s⟩ m →
      restore x (command (lists α) .delete ⟨[x],s⟩) =
      turn (lists α) List.length ⟨[x],s⟩) : False := by
  have eq := (ok (.live 0) _ ⟨rfl, Tracks.selected [] x []⟩).symm.trans
    (ok .deleted _ ⟨rfl, Tracks.lost x [x]⟩)
  exact (by decide : Status.live 0 ≠ .deleted) (congrArg State.status eq)

/-- Alternative spelling with its own implementation. -/
inductive Transfer : Ty → Ty → Type where
  | moveHead : Transfer .base .base

abbrev Plus (α : Type) := SquareKit.STLCSignature.Add (Extension.Prim α) Transfer

def erase : {s t : Ty} → Plus α s t → Extension.Prim α s t
  | _, _, .inl p => p
  | _, _, .inr .moveHead => .inr .rotate

def extended :
    STLCRelations.Primitives ⟨State Q, Marked α, Related rel token⟩
      (Plus α) (fun p => meaning (erase p)) where
  impl p := match p with
    | .inl p => (primitives a sim sizeLaw token).impl p
    | .inr .moveHead => expanded a size
  correct p := by
    cases p with
    | inl p => exact (primitives a sim sizeLaw token).correct p
    | inr p =>
      cases p
      intro r m h
      change Related rel token (expanded a size r) m.turn
      rw [expanded_eq a sim sizeLaw token h]
      exact (primitives a sim sizeLaw token).correct (.inr .rotate) h

theorem old_compile (t : Term (Extension.Prim α) Γ u) :
    compile (STLCRelations.target _ (extended a sim sizeLaw token))
      (SquareKit.STLCSignature.map Sum.inl t) =
    compile (STLCRelations.target _ (primitives a sim sizeLaw token)) t :=
  SquareKit.STLCSignature.compile_target Sum.inl _ t

theorem erase_preserves (t : Term (Plus α) [.base] .base)
    {r : State Q} {m : Marked α} (h : Related rel token r m) :
    Related rel token
      ((compile (STLCRelations.target _ (extended a sim sizeLaw token)) t).impl ((),r))
      (reference (SquareKit.STLCSignature.map erase t) m) := by
  rw [reference, SquareKit.STLCSignature.eval_map]
  exact STLCRelations.compile_preserves _ (extended a sim sizeLaw token) t
    (r := ((),r)) (s := ((),m)) (show True ∧ Related rel token r m from ⟨trivial,h⟩)

end Sequences.AbstractFIFO.Occurrence

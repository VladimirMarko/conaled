import Examples.StyleEvidence

/-! Recover old first-match answers from last-match answers. Only a
named operation can differ, and its resolved literal is Boolean. -/
namespace StyleRepair.Publication.Evidence
open Durability Durability.Publication Evolution Incremental.Future

def produced (p : Program) (old : Bool) := if old then original p else current p

def residual (p : Program) (old : Bool) := old && !(check p).1

def invert : Op → IR → IR
  | .named, some (.fixed b) => some (.fixed (!b))
  | _, v => v

def recover (p : Program) (changed : Bool) : Values :=
  let vs := (Remote.shared p).1
  if changed then List.zipWith invert (view p.lines) vs else vs

theorem recover_false (p : Program) : recover p false = current p := Remote.shared_eq p

private theorem invert_lookup (xs : Shared.Scope)
    (ne : resolve (.lookup xs) ≠ (lastX xs).1) :
    invert .named (lastX xs).1 = resolve (.lookup xs) := by
  have missing : xs.lookup 'x' = none ↔ xs.reverse.lookup 'x' = none := by
    simp [List.lookup_eq_none_iff]
  rw [lastX_eq] at ne ⊢
  simp only [resolve] at ne ⊢
  cases a : xs.lookup 'x' <;> cases b : xs.reverse.lookup 'x' <;> simp_all [invert]
  exact Bool.eq_not_of_ne (Ne.symm ne)

theorem recover_eq (p : Program) (old : Bool) :
    recover p (residual p old) = produced p old := by
  cases old with
  | false => exact recover_false _
  | true =>
    by_cases eq : original p = current p
    · simp [residual, (check_iff p).mpr eq, eq, produced, recover_false]
    have ne : resolve (.lookup p.scope) ≠ (lastX p.scope).1 :=
      fun h => eq ((values_iff p).mpr fun _ => h)
    have no := Bool.not_eq_true _ |>.mp ((check_iff p).not.mpr eq)
    simp [recover, residual, Remote.shared_eq, no, produced, current, original, discover,
      List.map_map, List.zipWith_map_right, List.zipWith_self]
    intro op _
    cases op with
    | named => exact invert_lookup _ ne
    | _ => rfl

theorem produced_length (p : Program) (old : Bool) :
    (produced p old).length = (view p.lines).length := by
  cases old <;> simp [produced, original, current, discover]

/-- Exactly one possible observation for compatible captures, two otherwise. -/
theorem no_bit_iff (q : Record Program) :
    Refines (fun _ : Bool => ()) (outcomes q ∘ produced q.payload) ↔ (check q.payload).1 := by
  rw [sufficient_iff q _ (produced_length _) _, check_iff]
  constructor
  · intro h
    exact h (s := true) (t := false) rfl
  · intro h a b _
    simp [produced, h]

theorem minimal (q : Record Program) {W : Type} (code : Bool → W) :
    Refines code (outcomes q ∘ produced q.payload) ↔ Refines code (residual q.payload) := by
  rw [sufficient_iff q _ (produced_length _) _]
  constructor
  · intro h a b eq
    have same := h eq
    cases a <;> cases b <;> simp [residual, check_iff] <;>
      first | exact same | exact same.symm
  · intro h a b eq
    rw [← recover_eq, ← recover_eq, h eq]

/-- During conversion each record can have its own producer. -/
def convert (e : Record (Program × Bool)) : Record (Program × Bool) :=
  ⟨e.session, e.id, e.payload.1, residual e.payload.1 e.payload.2⟩

theorem convert_eq (e : Record (Program × Bool)) :
    decode recover (convert e) = decode produced e := by
  simp [decode, convert, History.request, recover_eq]

/-- Alternative conversion when admitted values still exist but the old
producer has already disappeared. This is not a check of untrusted data. -/
def fromValues (e : Record (Program × Values)) : Record (Program × Bool) :=
  ⟨e.session, e.id, e.payload.1, decide (e.payload.2 ≠ (Remote.shared e.payload.1).1)⟩

theorem fromValues_eq (e : Record (Program × Bool)) :
    fromValues (decode produced e) = convert e := by
  rcases e with ⟨s,i,p,b⟩
  cases b
  · simp [fromValues, decode, keep, History.request, convert, produced, residual, Remote.shared_eq]
  · by_cases h : (check p).1
    · simp [fromValues, decode, keep, History.request, convert, produced, residual,
        Remote.shared_eq, h, (check_iff _).mp h]
    · simp [fromValues, decode, keep, History.request, convert, produced, residual,
        Remote.shared_eq, h, (check_iff _).not.mp h]

theorem switch (h : History.Archive Program Bool) (xs : List Exact.Attempt) :
    let t := Exact.runAll (deliver recover false) (h.map convert) xs
    Exact.runAll Remote.spec (h.map (decode produced)) xs = (t.1, t.2.map (decode recover)) := by
  simpa only [List.map_map, Function.comp_def, convert_eq] using
    history recover false recover_false (h.map convert) xs

theorem reports (h : History.Archive Program Bool) (xs : List Exact.Attempt) (k : Nat × Nat) :
    read recover (Exact.runAll (deliver recover false) (h.map convert) xs).2 k =
      display (Exact.runAll Remote.spec (h.map (decode produced)) xs).2 k := by
  rw [switch, read_eq]

/-- A second, independent change resolves a constant theme directly
to a literal. It changes the packet but lowering already folds it. -/
def foldTheme : IR → IR
  | some (.branch a b) => if a = b then some (.fixed a) else some (.branch a b)
  | v => v

theorem emit_foldTheme (v : IR) : emit (foldTheme v) = emit v := by
  match v with
  | some (.branch a b) => by_cases h : a = b <;> simp [foldTheme, h, emit, lower]
  | none | some .current | some (.fixed _) | some .external => rfl

abbrev Choice := Bool × Bool

def produceTwo (p : Program) (v : Choice) :=
  (produced p v.1).map (if v.2 then foldTheme else id)

def recoverTwo (p : Program) (bits : Choice) :=
  let vs := recover p bits.1
  if bits.2 then vs.map foldTheme else vs

def convertTwo (p : Program) (v : Choice) : Choice :=
  (residual p v.1, v.2)

theorem recoverTwo_eq (p : Program) (v : Choice) :
    recoverTwo p (convertTwo p v) = produceTwo p v := by
  simp only [recoverTwo, convertTwo, recover_eq, produceTwo]
  split <;> simp

theorem recoverTwo_now (p : Program) : recoverTwo p (false,false) = current p :=
  recover_false _

theorem same_blocks (p : Program) (a : Bool) :
    (produceTwo p (a,true)).map emit = (produceTwo p (a,false)).map emit := by
  simp [produceTwo, List.map_map, Function.comp_def, emit_foldTheme]

end StyleRepair.Publication.Evidence

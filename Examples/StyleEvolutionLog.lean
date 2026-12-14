import Applications.Durability.History
import Examples.StyleEvolution

namespace StyleRepair.Publication.Evolution
open Durability Durability.Publication History

abbrev Book := Archive Program Values

/-- Save the already admitted resolutions. After this extraction
historical display needs no name resolver. -/
def extract (e : Record Saved) : Record (Program × Values) :=
  ⟨e.session, e.id, e.payload.input, e.payload.rows.map Prod.snd⟩

theorem extract_eq (e : Record Saved) :
    extract e = evaluate original (Receipt.strip e) := by
  simp [extract, e.payload.valid, evaluate, Receipt.strip, original, produce,
    List.map_map, Function.comp_def]

theorem extract_log (h : Log) :
    h.map extract = (h.map Receipt.strip).map (evaluate original) := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => extract_eq e

def display (b : Book) (key : Nat × Nat) :=
  (lookup key b).map fun e => report e.payload.1 (e.payload.2.map emit)

theorem display_eq (h : Log) (key : Nat × Nat) :
    display (h.map extract) key = Exact.read h key := by
  rw [display, extract_log, lookup_evaluate, Receipt.lookup_strip, Exact.read]
  cases lookup key h with
  | none => rfl
  | some e =>
    simp only [Option.map_some, evaluate, Receipt.strip, Exact.blocks_eq]
    rfl

abbrev Requests := List (Record Program × Cut)

/-- The old acknowledgment continues to name its original answer through
arbitrary new local requests, including interrupts, retries and conflicts. -/
theorem historical {before after : List (Event Saved)} {q : Record Program} {s h}
    (trace : s ∈ targetBehaviors (before ++ .acknowledge (saved q) :: after))
    (ready : s.cache = some h) (qs : Requests) :
    display (History.run (History.send current) (h.map extract) qs).2 q.key =
      some (report q.payload (compile q.payload)) := by
  have found : lookup q.key (h.map extract) = some (evaluate original q) := by
    rw [extract_log, lookup_evaluate, Receipt.lookup_strip]
    have he : lookup q.key h = some (saved q) := lookup_ack trace ready
    rw [he]
    rfl
  rw [display, keep_history current found qs]
  rfl

/-- The alternative starts from an old capture journal. Inspect every
record even when a previous one has failed. Count logical binding probes. -/
def audit : Exact.Journal → Bool × Nat
  | [] => (true, 0)
  | e :: es =>
    let here := check e.payload
    let tail := audit es
    (here.1 && tail.1, here.2 + tail.2)

theorem audit_cost (j : Exact.Journal) :
    (audit j).2 = (j.map fun e => (check e.payload).2).sum := by
  induction j <;> simp_all [audit]

theorem audit_iff (j : Exact.Journal) :
    (audit j).1 ↔ j.map (evaluate original) = j.map (evaluate current) := by
  induction j with
  | nil => simp [audit]
  | cons q j ih =>
    simp only [audit, Bool.and_eq_true, check_iff, ih, List.map_cons, List.cons.injEq]
    simp [evaluate]

/-- Forget the old interpretation only after checking this entire journal. -/
def migrate (j : Exact.Journal) : Option Exact.Journal :=
  if (audit j).1 then some j else none

theorem migrate_iff (j : Exact.Journal) :
    migrate j = some j ↔ Compatible current (j.map (evaluate original)) := by
  rw [← recover_iff]
  simp [migrate, audit_iff, List.map_map, Function.comp_def]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

theorem continuation {j j' : Exact.Journal} (ok : migrate j = some j') (qs : Requests) :
    let t := History.run submit j' qs
    History.run (History.send current) (j.map (evaluate original)) qs =
      (t.1, t.2.map (evaluate current)) := by
  have eq : j = j' := by
    unfold migrate at ok
    split at ok <;> simp_all
  subst j'
  simpa [List.map_map, Function.comp_def] using resume current ((migrate_iff j).mp ok) qs

/-- Read only the requested record in a successfully migrated journal. -/
def read (j : Exact.Journal) (key : Nat × Nat) :=
  (lookup key j).map fun q => report q.payload ((current q.payload).map emit)

theorem migrated_read {j j' : Exact.Journal} (ok : migrate j = some j') (qs : Requests)
    (key : Nat × Nat) :
    read (History.run submit j' qs).2 key =
      display (History.run (History.send current) (j.map (evaluate original)) qs).2 key := by
  rw [continuation ok, display]
  simp [lookup_evaluate, read, Option.map_map, Function.comp_def, evaluate]

/-- When global migration fails, retain old values only on incompatible
records. A missing override means the new producer is authoritative. -/
abbrev Sparse := Archive Program (Option Values)

def compact (e : Record Saved) : Record (Program × Option Values) :=
  ⟨e.session, e.id, e.payload.input,
    if (check e.payload.input).1 then none else some (e.payload.rows.map Prod.snd)⟩

def decode (e : Record (Program × Option Values)) : Record (Program × Values) :=
  ⟨e.session, e.id, e.payload.1,
    match e.payload.2 with
    | some vs => vs
    | none => current e.payload.1⟩

theorem decode_compact (e : Record Saved) : decode (compact e) = extract e := by
  unfold compact
  split
  · rename_i ok
    rw [extract_eq]
    simp [decode, Receipt.strip, evaluate, (check_iff _).mp ok]
  · rfl

def deferred (_ : Program) : Option Values := none

theorem sparse_history (h : Log) (qs : Requests) :
    let t := History.run (History.send deferred) (h.map compact) qs
    History.run (History.send current) (h.map extract) qs = (t.1, t.2.map decode) := by
  simpa [List.map_map, Function.comp_def, decode_compact] using
    History.interpret current deferred decode (fun _ => rfl) (fun _ => rfl) (h.map compact) qs

def sparseRead (h : Sparse) (k : Nat × Nat) :=
  (lookup k h).map fun e =>
    let v := (decode e).payload
    report v.1 (v.2.map emit)

theorem sparseRead_eq_display (h : Log) (qs : Requests) (k : Nat × Nat) :
    sparseRead (History.run (History.send deferred) (h.map compact) qs).2 k =
      display (History.run (History.send current) (h.map extract) qs).2 k := by
  rw [sparse_history, display]
  simp [History.lookup_map decode (fun _ => rfl), sparseRead, Option.map_map, Function.comp_def]

end StyleRepair.Publication.Evolution

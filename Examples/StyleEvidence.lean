import Examples.StyleRemoteWork

/-! Which possible historical resolutions must an owner distinguish?
The request key, complete capture and present interpretation are fixed. -/
namespace StyleRepair.Publication.Evidence
open Durability Durability.Publication Evolution Shared Incremental.Future

def packet (p : Program) (vs : Values) : Packet :=
  ⟨p.scope, p.theme, (view p.lines).zip vs⟩

theorem packet_eq {p : Program} {vs : Values} (len : vs.length = (view p.lines).length) :
    (expand (packet p vs)).map Prod.fst = discover p ∧
    (expand (packet p vs)).map Prod.snd = vs := by
  constructor
  · rw [← metadata_iff]
    simp only [metadata, packet, List.map_fst_zip len.ge]
    simp [compareScope_iff, apply_ite]
  · rw [Remote.expanded]
    exact List.map_snd_zip len.le

def keep (q : Record Program) (vs : Values) : Record (Program × Values) :=
  ⟨q.session, q.id, q.payload, vs⟩

/-- One exact retry separates any two different admissible value vectors. -/
theorem replay_iff {q : Record Program} {vs : Values}
    (len : vs.length = (view q.payload.lines).length) (h : Book) (old : Values)
    (found : lookup q.key h = some (keep q old)) :
    (Remote.spec h q (packet q.payload vs) .complete).1 = .submitted .replayed ↔ vs = old := by
  have eq : (History.send current h q .complete).status = .replayed := by
    simp [History.send, found, keep, History.request]
  rw [← eq, Remote.admitted_iff, (packet_eq len).1, (packet_eq len).2, found]
  simp [Remote.expected, keep]

def outcomes (q : Record Program) (vs : Values) (xs : List Exact.Attempt) (k : Nat × Nat) :=
  let t := Exact.runAll Remote.spec [keep q vs] xs
  (t.1, display t.2 k)

theorem outcomes_iff {q : Record Program} {vs : Values}
    (len : vs.length = (view q.payload.lines).length) (ws : Values) :
    outcomes q vs = outcomes q ws ↔ vs = ws := by
  refine ⟨fun eq => ?_, fun h => congrArg (outcomes q) h⟩
  have test (v : Values) := replay_iff (q := q) len [keep q v] v
    (by simp [lookup, keep, Record.key])
  have answers := congrArg Prod.fst
    (congrFun (congrFun eq [⟨q,packet q.payload vs,.complete⟩]) q.key)
  simp only [outcomes, Exact.runAll, List.cons.injEq] at answers
  exact (test ws).mp (answers.1 ▸ (test vs).mpr rfl)

variable {A W : Type}

/-- The criterion is per capture. A code need only separate histories
that produced different value vectors, even for many possible producers. -/
theorem sufficient_iff (q : Record Program) (v : A → Values)
    (len : ∀ a, (v a).length = (view q.payload.lines).length) (code : A → W) :
    Refines code (outcomes q ∘ v) ↔ Refines code v := by
  constructor
  · intro h a b eq
    exact (outcomes_iff (q := q) (len a) (v b)).mp (h eq)
  · intro h a b eq
    exact congrArg (outcomes q) (h eq)

/-- Existence alone supplies no algorithm for decoding the retained code. -/
theorem decoder_iff (v : A → Values) (code : A → W) :
    (∃ read : W → Values, ∀ a, read (code a) = v a) ↔ Refines code v := by
  constructor
  · rintro ⟨read,h⟩ a b eq
    rw [← h, ← h, eq]
  · intro h
    have factor : Function.FactorsThrough v code := h
    exact ⟨_, factor.extend_apply (fun _ => [])⟩

section Owner
open History
variable (restore : Program → W → Values) (fresh : W)

def decode (e : Record (Program × W)) : Record (Program × Values) :=
  keep (request e) (restore e.payload.1 e.payload.2)

def read (h : Archive Program W) (k : Nat × Nat) :=
  (lookup k h).map fun e =>
    report e.payload.1 ((restore e.payload.1 e.payload.2).map emit)

theorem read_eq (h : Archive Program W) (k : Nat × Nat) :
    read restore h k = display (h.map (decode restore)) k := by
  rw [display, lookup_map (decode restore) (fun _ => rfl)]
  simp [read, Option.map_map, Function.comp_def, decode, keep, request]

/-- Resolve just the requested input. Reuse the ordinary submission path
after validation, paying for its second search on success. -/
def deliver (h : Archive Program W) (q : Record Program) (w : Packet) (c : Cut) :
    Decision × Archive Program W :=
  if (metadata q.payload w).1 then
    let code := match lookup q.key h with
      | none => fresh
      | some e => if e.payload.1 = q.payload then e.payload.2 else fresh
    if (Remote.compareValues w.rows (restore q.payload code)).1 then
      let t := History.send (fun _ => fresh) h q c
      (.submitted t.status, t.history)
    else (.refused .content, h)
  else (.refused .metadata, h)

variable (now : ∀ p, restore p fresh = current p)
include now

theorem deliver_eq (h : Archive Program W) (q : Record Program) (w : Packet) (c : Cut) :
    let t := deliver restore fresh h q w c
    Remote.spec (h.map (decode restore)) q w c = (t.1, t.2.map (decode restore)) := by
  have eq : Remote.expected q (lookup q.key (h.map (decode restore))) =
      restore q.payload (match lookup q.key h with
        | none => fresh
        | some e => if e.payload.1 = q.payload then e.payload.2 else fresh) := by
    rw [lookup_map (decode restore) (fun _ => rfl)]
    cases lookup q.key h with
    | none => exact (now _).symm
    | some e =>
      simp only [Option.map_some, Remote.expected, decode, keep, request]
      split <;> simp_all
  have one := interpret current (fun _ => fresh) (decode restore) (fun _ => rfl)
    (fun r => by simp [decode, keep, evaluate, request, now]) h [(q,c)]
  simp only [History.run, List.cons.injEq, Prod.mk.injEq] at one
  simp only [Remote.spec, deliver, metadata_iff, Remote.compareValues_iff, eq, Remote.expanded,
    one.1.1, one.2]
  split_ifs <;> first | rfl | contradiction

theorem history (h : Archive Program W) (xs : List Exact.Attempt) :
    let t := Exact.runAll (deliver restore fresh) h xs
    Exact.runAll Remote.spec (h.map (decode restore)) xs = (t.1, t.2.map (decode restore)) := by
  induction xs generalizing h with
  | nil => rfl
  | cons _ _ ih => simp only [Exact.runAll, deliver_eq restore fresh now, ih]

theorem read_history (h : Archive Program W) (xs : List Exact.Attempt) (k : Nat × Nat) :
    read restore (Exact.runAll (deliver restore fresh) h xs).2 k =
      display (Exact.runAll Remote.spec (h.map (decode restore)) xs).2 k := by
  rw [history restore fresh now, read_eq]

end Owner
end StyleRepair.Publication.Evidence

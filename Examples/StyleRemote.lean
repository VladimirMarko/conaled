import Examples.StyleEvolutionLog

/-! Remote validation at a serialized owner. A prior commitment governs
only the exact request it answered. Other captures must satisfy today's
rule, including a capture that would conflict after validation. -/
namespace StyleRepair.Publication.Remote
open Durability Durability.Publication Shared Evolution

def expected (q : Record Program) : Option (Record (Program × Values)) → Values
  | none => current q.payload
  | some e => if e.payload.1 = q.payload then e.payload.2 else current q.payload

/-- Independent reference on a full book. Rejection never changes it. -/
def spec (h : Book) (q : Record Program) (w : Packet) (c : Cut) : Decision × Book :=
  let rows := expand w
  if rows.map Prod.fst ≠ discover q.payload then (.refused .metadata, h)
  else if rows.map Prod.snd ≠ expected q (lookup q.key h) then (.refused .content, h)
  else
    let t := History.send current h q c
    (.submitted t.status, t.history)

theorem admitted_iff (h : Book) (q : Record Program) (w : Packet) (c : Cut) :
    (spec h q w c).1 = .submitted (History.send current h q c).status ↔
      (expand w).map Prod.fst = discover q.payload ∧
      (expand w).map Prod.snd = expected q (lookup q.key h) := by
  unfold spec
  dsimp only
  split_ifs <;> simp_all

theorem stable {h : Book} {k : Nat × Nat} {e : Record (Program × Values)}
    (old : lookup k h = some e) (q : Record Program) (w : Packet) (c : Cut) :
    lookup k (spec h q w c).2 = some e := by
  unfold spec
  dsimp only
  split_ifs <;> first | exact old | exact History.keep current old q c

theorem stable_history {h : Book} {k : Nat × Nat} {e : Record (Program × Values)}
    (old : lookup k h = some e) (xs : List Exact.Attempt) :
    lookup k (Exact.runAll spec h xs).2 = some e := by
  induction xs generalizing h with
  | nil => exact old
  | cons a _ ih => exact ih (stable old a.request a.packet a.cut)

/-- A single last-match search for all named stamps in this request. -/
def shared (p : Program) : Values × Nat :=
  let tags := view p.lines
  let v := if .named ∈ tags then lastX p.scope else (none, 0)
  (tags.map (resultFor p v.1), v.2)

theorem shared_eq (p : Program) : (shared p).1 = current p := by
  simp only [shared, current, discover, List.map_map]
  apply List.map_congr_left
  intro op h
  cases op <;> simp [resultFor, query, resolveLast, h]

theorem shared_cost (p : Program) :
    (shared p).2 = if .named ∈ view p.lines then p.scope.length else 0 := by
  unfold shared
  dsimp only
  split <;> simp [lastX_eq]

/-- Use the current packet format with last-match values and the original
scope order. Merely reversing the environment field would change keys. -/
def offer (p : Program) : Packet :=
  let tags := view p.lines
  ⟨if .named ∈ tags then p.scope else [], p.theme, tags.zip (shared p).1⟩

theorem offer_ok (p : Program) :
    (expand (offer p)).map Prod.fst = discover p ∧
    (expand (offer p)).map Prod.snd = current p := by
  simp only [offer, shared_eq, current, discover, List.map_map]
  have zip (xs : List Op) (f : Op → IR) :
      xs.zip (xs.map f) = xs.map fun op => (op, f op) := by
    induction xs <;> simp_all
  rw [zip]
  constructor
  · simp only [expand, List.map_map]
    exact List.map_congr_left fun op h => by
      cases op <;> simp [query, Packet.env, Function.comp_def, h]
  · simp [expand, List.map_map, Function.comp_def]

theorem fresh_offer {h : Book} {q : Record Program} (c : Cut)
    (miss : lookup q.key h = none) :
    (spec h q (offer q.payload) c).1 = .submitted (History.send current h q c).status := by
  rw [admitted_iff, miss]
  exact offer_ok _

/-- Agreement on this capture is both necessary and sufficient for
a current packet to validate against an original commitment. -/
theorem retry_iff {h : Book} {q : Record Program} (c : Cut)
    (found : lookup q.key h = some (History.evaluate original q)) :
    (spec h q (offer q.payload) c).1 = .submitted .replayed ↔ (check q.payload).1 := by
  have eq : (History.send current h q c).status = .replayed := by
    simp [History.send, found]
  rw [← eq, admitted_iff, found, (offer_ok _).1, (offer_ok _).2, check_iff]
  simp [expected, History.evaluate, eq_comm]

theorem retry_old {h : Book} {q : Record Program} (c : Cut)
    (found : lookup q.key h = some (History.evaluate original q)) :
    spec h q (pack q.payload) c = (.submitted .replayed, h) := by
  simp [spec, pack_eq, produce, List.map_map, Function.comp_def, found, expected,
    History.evaluate, History.send, History.request, original]

/-- When an override is present, no resolver is needed for this check. -/
def values (p : Program) : Option Values → Values × Nat
  | some vs => (vs, 0)
  | none => shared p

theorem values_eq (p : Program) (v : Option Values) :
    (values p v).1 = (decode ⟨0,0,p,v⟩).payload.2 := by
  cases v with
  | none => exact shared_eq p
  | some => rfl

/-- The decision depends only on the ordered expanded values once the
existing metadata test has established exact ordered keys. -/
theorem expanded (w : Packet) : (expand w).map Prod.snd = w.rows.map Prod.snd := by
  simp [expand, List.map_map, Function.comp_def]

end StyleRepair.Publication.Remote

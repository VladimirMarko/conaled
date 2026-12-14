import Applications.Durability.Batch
import Examples.StylePublication

/-! Share the input environment across a typed response. A sender can
lie about the environment, drop or reorder operations and alter values. -/
namespace StyleRepair.Publication.Shared

open Durability Durability.Publication

abbrev Scope := List (Char × Bool)

structure Packet where
  scope : Scope
  theme : Bool × Bool
  rows : List (Op × IR)
  deriving Repr

def Packet.env (w : Packet) : Program :=
  { lines := [], scope := w.scope, theme := w.theme }

def expand (w : Packet) : List Pair :=
  w.rows.map fun row => (query w.env row.1, row.2)

/-- Count inspected binding pairs, excluding list terminators. -/
def compareScope : Scope → Scope → Bool × Nat
  | [], [] => (true, 0)
  | [], _ | _, [] => (false, 0)
  | x :: xs, y :: ys =>
    if x = y then
      let r := compareScope xs ys
      (r.1, r.2 + 1)
    else (false, 1)

theorem compareScope_iff (xs ys : Scope) : (compareScope xs ys).1 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareScope]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareScope]
    | cons y ys => by_cases h : x = y <;> simp [compareScope, h, ih]

/-- Count names inspected through the first matching binding or end. -/
def search : Scope → IR × Nat
  | [] => (none, 0)
  | (c, v) :: xs =>
    if 'x' == c then (some (.fixed v), 1)
    else
      let r := search xs
      (r.1, r.2 + 1)

theorem search_eq (xs : Scope) : (search xs).1 = resolve (.lookup xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, v⟩
    cases h : 'x' == c <;> simp [search, resolve, List.lookup_cons, h, ih]

def metadata (p : Program) (w : Packet) : Bool × Nat :=
  let tags := w.rows.map Prod.fst
  if tags ≠ view p.lines then (false, 0)
  else if .theme ∈ tags ∧ w.theme ≠ p.theme then (false, 0)
  else if .named ∈ tags then compareScope w.scope p.scope
  else (true, 0)

def tag : Query → Op
  | .blue => .blue
  | .stamp => .stamp
  | .lookup _ => .named
  | .theme _ => .theme
  | .call => .call

theorem tag_query (p : Program) (op : Op) : tag (query p op) = op := by cases op <;> rfl

theorem keys_iff (p q : Program) (xs ys : List Op) :
    xs.map (query p) = ys.map (query q) ↔
      xs = ys ∧ (.theme ∈ xs → p.theme = q.theme) ∧ (.named ∈ xs → p.scope = q.scope) := by
  constructor
  · intro eq
    have xy : xs = ys := by
      simpa [List.map_map, Function.comp_def, tag_query] using congrArg (List.map tag) eq
    subst ys
    have same := List.map_inj_left.mp eq
    exact ⟨rfl, fun h => Query.theme.inj (same .theme h), fun h => Query.lookup.inj (same .named h)⟩
  · rintro ⟨rfl, ht, hn⟩
    apply List.map_congr_left
    intro op h
    cases op <;> simp [query, ht, hn, h]

theorem metadata_iff (p : Program) (w : Packet) :
    (metadata p w).1 ↔ (expand w).map Prod.fst = discover p := by
  have eq : (expand w).map Prod.fst = (w.rows.map Prod.fst).map (query w.env) := by
    simp [expand, List.map_map, Function.comp_def]
  rw [eq, discover, keys_iff]
  unfold metadata
  dsimp only [Packet.env]
  split_ifs <;> (try rw [compareScope_iff]) <;> grind

def resultFor (env : Program) (shared : IR) : Op → IR
  | .named => shared
  | op => resolve (query env op)

def once (p : Program) (tags : List Op) : IR × Nat :=
  if .named ∈ tags then search p.scope else (none, 0)

theorem resultFor_eq (p : Program) {tags : List Op} {op : Op} (h : op ∈ tags) :
    resultFor p (once p tags).1 op = resolve (query p op) := by
  cases op <;> try rfl
  simp [resultFor, once, h, search_eq, query]

def content (w : Packet) : Bool × Nat :=
  let r := once w.env (w.rows.map Prod.fst)
  (w.rows.all (fun row => decide (row.2 = resultFor w.env r.1 row.1)), r.2)

theorem content_iff (w : Packet) :
    (content w).1 ↔ ∀ p ∈ expand w, p.2 = resolve p.1 := by
  simp only [content, List.all_eq_true, decide_eq_true_eq, expand, List.forall_mem_map]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  rw [resultFor_eq _ (List.mem_map_of_mem h)]

def checker : Batch discover resolve Packet where
  expand := expand
  metadata p w := (metadata p w).1
  content w := (content w).1
  metadata_iff := metadata_iff
  content_iff := content_iff

/-- Honest producer. Omit unused scope by sending an empty list. -/
def pack (p : Program) : Packet :=
  let tags := view p.lines
  let s := if .named ∈ tags then p.scope else []
  let v := (once p tags).1
  ⟨s, p.theme, tags.map (fun op => (op, resultFor p v op))⟩

theorem pack_eq (p : Program) : expand (pack p) = produce discover resolve p := by
  simp only [pack, expand, produce, discover, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op h
  rw [resultFor_eq _ h]
  cases op <;> simp [Packet.env, query, h]

/-- Local control shares the lookup without producing or validating a message. -/
def localRows (p : Program) : List Pair :=
  let tags := view p.lines
  let v := (once p tags).1
  tags.map fun op => (query p op, resultFor p v op)

theorem localRows_eq (p : Program) : localRows p = produce discover resolve p := by
  simp only [localRows, produce, discover, List.map_map, Function.comp_def]
  exact List.map_congr_left fun op h => Prod.ext rfl (resultFor_eq p h)

def deliver (h : Log) (q : Record Program) (w : Packet) (c : Cut) : Decision × Log :=
  match checker.check q w with
  | .error reason => (.refused reason, h)
  | .ok e =>
    let t := submit h e c
    (.submitted t.status, t.history)

theorem deliver_eq (h : Log) (q : Record Program) (w : Packet) (c : Cut) (host : Host) :
    deliver h q w c = receive h q ⟨host, .inl (expand w)⟩ c := by
  rw [deliver, checker.check_eq]
  rfl

theorem deliver_spec (h : Log) (q : Record Program) (w : Packet) (c : Cut) :
    let t := deliver h q w c
    match t.1 with
    | .submitted status =>
      Interaction.Events.Interpret SpecStep (events h (saved q) c status) (idle h) (idle t.2)
    | _ => t.2 = h := by
  rw [deliver_eq h q w c ⟨0, false⟩]
  exact receive_spec h q _ c

theorem honest (h : Log) (q : Record Program) (c : Cut) :
    deliver h q (pack q.payload) c =
      (.submitted (submit h (saved q) c).status, (submit h (saved q) c).history) := by
  rw [deliver, checker.accepted q _ (pack_eq q.payload)]
  rfl

theorem checked_report (q : Record Program) (w : Packet) (e : Record Saved)
    (ok : checker.check q w = .ok e) :
    e = saved q ∧
    report q.payload (build q.payload (restore e.payload)).blocks =
      report q.payload (compile q.payload) := by
  rw [checker.check_eq] at ok
  exact ⟨((admitted_iff discover resolve q _ _).mp ok).2,
    (from_saved q.payload e.payload).1⟩

end StyleRepair.Publication.Shared

import Applications.Incremental.Pass

/-! Snapshot-relative edits of two ordered regions. Contexts are per
region. A move transfers source, then prepares it in the destination.
A local edit may have a cheaper action on a prepared entry. -/
namespace Incremental.Linked

variable {E A B D : Type}

structure Region (E A : Type) where
  context : E
  items : List A
  deriving Repr, DecidableEq

inductive Side where
  | left | right
  deriving Repr, DecidableEq

structure Page (E A : Type) where
  left : Region E A
  right : Region E A
  deriving Repr, DecidableEq

def Page.get (p : Page E A) : Side → Region E A
  | .left => p.left
  | .right => p.right

def Page.set (p : Page E A) (s : Side) (r : Region E A) : Page E A :=
  match s with
  | .left => { p with left := r }
  | .right => { p with right := r }

inductive Edit (E A D : Type) where
  | insert (s : Side) (a : A)
  | delete (s : Side) (index : Nat)
  | move (s : Side) (index : Nat) (dest : Side)
  | amend (s : Side) (index : Nat) (d : D)
  | rebind (s : Side) (context : E)
  deriving Repr, DecidableEq

structure Request (E A D : Type) where
  revision : Nat
  edit : Edit E A D
  deriving Repr, DecidableEq

inductive Reply where
  | accepted | stale | missing
  deriving Repr, DecidableEq

structure Session (E A : Type) where
  revision : Nat
  page : Page E A
  reply : Reply
  deriving Repr, DecidableEq

/-- Context-sensitive preparation of independent items. -/
structure Adapter (E A D B : Type) where
  prepare : E → A → B
  source : B → A
  amend : D → B → B

def plain (change : D → A → A) : Adapter E A D A := ⟨fun _ => id, id, change⟩

variable (r : Adapter E A D B)

def Region.map (f : E → A → B) (s : Region E A) : Region E B :=
  ⟨s.context, s.items.map (f s.context)⟩

def Page.map (f : E → A → B) (p : Page E A) : Page E B :=
  ⟨p.left.map f, p.right.map f⟩

def store (s : Session E A) : Session E B :=
  ⟨s.revision, s.page.map r.prepare, s.reply⟩

def prepend (p : Page E B) (side : Side) (a : A) : Page E B :=
  let t := p.get side
  p.set side { t with items := r.prepare t.context a :: t.items }

/-- Insertions and moves target the front. The origin index is checked
before deleting, including when both sides coincide. -/
def attempt (p : Page E B) : Edit E A D → Option (Page E B)
  | .insert s a => some (prepend r p s a)
  | .delete s i =>
    let t := p.get s
    t.items[i]?.map fun _ => p.set s { t with items := t.items.eraseIdx i }
  | .move s i dest =>
    let t := p.get s
    t.items[i]?.map fun b =>
      prepend r (p.set s { t with items := t.items.eraseIdx i }) dest (r.source b)
  | .amend s i d =>
    let t := p.get s
    t.items[i]?.map fun b => p.set s { t with items := t.items.set i (r.amend d b) }
  | .rebind s e =>
    let t := p.get s
    some (p.set s ⟨e, t.items.map fun b => r.prepare e (r.source b)⟩)

def step (s : Session E B) (q : Request E A D) : Session E B :=
  if s.revision = q.revision then
    match attempt r s.page q.edit with
    | none => { s with reply := .missing }
    | some p => ⟨s.revision + 1, p, .accepted⟩
  else { s with reply := .stale }

structure Laws (change : D → A → A) : Prop where
  recover : ∀ e a, r.source (r.prepare e a) = a
  amend : ∀ e d a, r.amend d (r.prepare e a) = r.prepare e (change d a)

variable {r} {change : D → A → A}

private theorem get_map (p : Page E A) (s : Side) :
    (p.map r.prepare).get s = (p.get s).map r.prepare := by cases s <;> rfl

private theorem set_map (p : Page E A) (s : Side) (t : Region E A) :
    (p.set s t).map r.prepare = (p.map r.prepare).set s (t.map r.prepare) := by
  cases s <;> rfl

private theorem prepend_map (p : Page E A) (s : Side) (a : A) :
    (prepend (plain change) p s a).map r.prepare = prepend r (p.map r.prepare) s a := by
  cases s <;> rfl

theorem Laws.attempt_map (h : Laws r change) (p : Page E A) (e : Edit E A D) :
    attempt r (p.map r.prepare) e =
      (attempt (plain change) p e).map (Page.map r.prepare) := by
  cases e with
  | insert => simp [attempt, prepend_map]
  | delete s i | amend s i _ | move s i _ =>
    simp only [attempt, get_map, Region.map, List.getElem?_map]
    cases (p.get s).items[i]?
    · rfl
    · simp only [Option.map_some, prepend_map]
      simp [set_map, Region.map, plain, List.map_set,
        List.eraseIdx_eq_take_drop_succ, List.map_take, List.map_drop, h.recover, h.amend]
  | rebind s e =>
    simp [attempt, get_map, set_map, Region.map, plain, List.map_map,
      Function.comp_def, h.recover]

theorem Laws.step_store (h : Laws r change) (s : Session E A) (q : Request E A D) :
    step r (store r s) q = store r (step (plain change) s q) := by
  simp only [step, store, h.attempt_map]
  split
  · cases attempt (plain change) s.page q.edit <;> rfl
  · rfl

abbrev changes (a : Adapter E A D B) : ChangeObj :=
  ⟨Session E B, Request E A D, step a⟩

/-- Pass the same request to consumers of the prepared document.
Reading it requires no materialization of a flattened output. -/
abbrev ops (a : Adapter E A D B) (f : D → A → A) :
    Stateful.Ops (changes (plain (E := E) f)) (changes a) where
  State := Session E B
  init := store a
  repair s q := (step a s q, q)
  observe := id

theorem Laws.stateful (h : Laws r change) :
    Stateful.Laws (store r) (ops r change) (fun s t => t = store r s) where
  init _ := rfl
  repair s t q ht := by subst t; exact h.step_store s q
  observe _ _ ht := ht
  boundary _ _ _ _ := rfl

theorem Laws.history (h : Laws r change) (s : Session E A) (qs : List (Request E A D)) :
    qs.foldl (step r) (store r s) = store r (qs.foldl (step (plain change)) s) :=
  h.stateful.replay s _ (h.stateful.init s) qs

/-- Source-level counts for one step. Profiling may itself traverse the
lists to count their lengths. Neither repair nor alignment calls this. -/
structure Work where
  lookup : Nat
  editPath : Nat
  prepared : Nat
  retained : Nat
  deriving Repr, DecidableEq

def work (a : Adapter E A D B) (s : Session E B) (q : Request E A D) : Work :=
  let t := step a s q
  let n := t.page.left.items.length + t.page.right.items.length
  let indexed (side : Side) (i fresh : Nat) : Work :=
    match t.reply with
    | .missing => ⟨(s.page.get side).items.length, 0, 0, n⟩
    | .accepted => ⟨i + 1, i + 1, fresh, n⟩
    | .stale => ⟨0, 0, 0, n⟩
  if t.reply = .stale then ⟨0, 0, 0, n⟩ else
  match q.edit with
  | .insert .. => ⟨0, 0, 1, n⟩
  | .move side i _ => indexed side i 1
  | .delete side i | .amend side i _ => indexed side i 0
  | .rebind side _ => ⟨0, 0, (s.page.get side).items.length, n⟩

end Incremental.Linked

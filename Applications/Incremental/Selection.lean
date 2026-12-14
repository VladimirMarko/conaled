import Applications.Incremental.CursorSession

/-! A selection follows one occurrence from a given snapshot. The editor
retains just its current address. The reference labels every occurrence. -/
namespace Incremental.Selection
open Linked Cursor

variable {E A B D P : Type} {m : Layout B P}

abbrev Address := Side × Nat
abbrev Mark := Option Address

def shift (s : Side) (p : Mark) : Mark :=
  p.map fun (t, j) => (t, if t = s then j + 1 else j)

def erase (s : Side) (i : Nat) (p : Mark) : Mark :=
  p.bind fun (t, j) =>
    if t ≠ s ∨ j < i then some (t, j)
    else if i = j then none else some (t, j - 1)

/-- Only for accepted edits. A lost selection stays lost. -/
def transport (p : Mark) : Edit E A D → Mark
  | .insert s _ => shift s p
  | .delete s i => erase s i p
  | .move s i t => if p = some (s, i) then some (t, 0) else shift t (erase s i p)
  | .amend .. | .rebind .. => p

@[simp] theorem lost (e : Edit E A D) : transport none e = none := by
  cases e <;> rfl

inductive Id where
  | original (a : Address)
  | added (revision : Nat)
  deriving DecidableEq, Repr

/-- Store both lists eagerly. A function of the side could defer
every edit and re-evaluate a previous state twice on each move. -/
structure Labels where
  left : List Id
  right : List Id

def Labels.get (l : Labels) : Side → List Id
  | .left => l.left
  | .right => l.right

def Labels.both (f : Side → List Id) : Labels := ⟨f .left, f .right⟩

@[simp] theorem Labels.get_both (f : Side → List Id) (s : Side) :
    (both f).get s = f s := by cases s <;> rfl

def label (p : Page E A) : Labels := .both fun s =>
  (List.range (p.get s).items.length).map fun i => .original (s, i)

def push (s : Side) (x : Id) (l : Labels) : Labels :=
  .both fun t => if t = s then x :: l.get t else l.get t

def remove (s : Side) (i : Nat) (l : Labels) : Labels :=
  .both fun t => if t = s then (l.get t).eraseIdx i else l.get t

def relabel (l : Labels) (rev : Nat) : Edit E A D → Labels
  | .insert s _ => push s (.added rev) l
  | .delete s i => remove s i l
  | .move s i t =>
    match (l.get s)[i]? with
    | some x => push t x (remove s i l)
    | none => l
  | .amend .. | .rebind .. => l

def Tracks (a : Address) (l : Labels) (p : Mark) : Prop :=
  ∀ s i, (l.get s)[i]? = some (.original a) ↔ p = some (s, i)

variable {a : Address} {l : Labels} {p : Mark}

theorem Tracks.remove (h : Tracks a l p) (s : Side) (i : Nat) :
    Tracks a (Selection.remove s i l) (erase s i p) := by
  intro t j
  by_cases ht : t = s
  · subst t
    simp only [Selection.remove, Labels.get_both, ↓reduceIte, List.getElem?_eraseIdx]
    split <;> rw [h] <;> cases p with
    | none => simp [erase]
    | some b =>
      rcases b with ⟨u,k⟩
      by_cases hu : u = s
      · subst u
        simp only [erase, Option.bind_some, ne_eq, not_true_eq_false, false_or]
        split_ifs <;> simp <;> omega
      · simp [erase, hu]
  · rw [show (Selection.remove s i l).get t = l.get t by simp [Selection.remove, ht], h]
    cases p with
    | none => rfl
    | some b =>
      rcases b with ⟨u,k⟩
      by_cases hu : u = s
      · subst u
        simp only [erase, Option.bind_some]
        split_ifs <;> simp [Ne.symm ht]
      · simp [erase, hu]

theorem Tracks.push (h : Tracks a l p) (s : Side) (x : Id)
    (fresh : x = .original a → p = none) :
    Tracks a (Selection.push s x l) (if x = .original a then some (s, 0) else shift s p) := by
  intro t i
  by_cases ht : t = s
  · subst t
    cases i with
    | zero =>
      simp only [Selection.push, Labels.get_both, ↓reduceIte, List.getElem?_cons_zero,
        Option.some.injEq]
      split <;> cases p <;> simp_all [shift]
    | succ j =>
      simp only [Selection.push, Labels.get_both, ↓reduceIte, List.getElem?_cons_succ, h s j]
      split
      · rename_i hx
        simp [fresh hx]
      · cases p with
        | none => simp [shift]
        | some b => rcases b with ⟨u,k⟩; by_cases hu : u = s <;> simp [shift, hu]
  · rw [show (Selection.push s x l).get t = l.get t by simp [Selection.push, ht], h]
    split
    · rename_i hx
      simp [fresh hx, Ne.symm ht]
    · cases p with
      | none => simp [shift]
      | some b =>
        rcases b with ⟨u,k⟩
        by_cases hu : u = s <;> simp [shift, hu, Ne.symm ht]

def Aligned (l : Labels) (d : Page E A) : Prop :=
  ∀ s, (l.get s).length = (d.get s).items.length

variable {d : Page E A} {change : D → A → A}

private theorem get_move {s t : Side} {i : Nat} {d' : Page E A}
    (align : Aligned l d)
    (ok : attempt (plain change) d (.move s i t) = some d') :
    ∃ x, (l.get s)[i]? = some x := by
  suffices lt : i < (l.get s).length from ⟨_, List.getElem?_eq_getElem lt⟩
  rw [align]
  simp only [attempt] at ok
  cases h : (d.get s).items[i]? with
  | none => simp [h] at ok
  | some x => exact (List.getElem?_eq_some_iff.mp h).choose

theorem Tracks.relabel {e : Edit E A D} {d' : Page E A}
    (h : Tracks a l p) (align : Aligned l d)
    (ok : attempt (plain change) d e = some d') (rev : Nat) :
    Tracks a (Selection.relabel l rev e) (transport p e) := by
  cases e with
  | insert s _ => simpa [Selection.relabel, transport] using h.push s (.added rev) (by simp)
  | delete s i => exact h.remove s i
  | amend | rebind => exact h
  | move s i t =>
    obtain ⟨x,hx⟩ := get_move align ok
    have he : x = .original a ↔ p = some (s, i) := by rw [← h s i, hx, Option.some.injEq]
    have fresh (e : x = .original a) : erase s i p = none := by
      simp [he.mp e, erase]
    simpa only [Selection.relabel, transport, hx, he] using (h.remove s i).push t x fresh

theorem Aligned.relabel {e : Edit E A D} {d' : Page E A}
    (align : Aligned l d) (ok : attempt (plain change) d e = some d') (rev : Nat) :
    Aligned (Selection.relabel l rev e) d' := by
  intro u
  cases e with
  | insert s x | rebind s x =>
    simp only [attempt, Option.some.injEq] at ok
    subst d'
    cases s <;> cases u <;>
      simp [Selection.relabel, push, prepend, Page.get, Page.set, align _]
  | delete s i | amend s i _ =>
    simp only [attempt, Option.map_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    cases s <;> cases u <;>
      simp [Selection.relabel, remove, Page.get, Page.set, List.eraseIdx_eq_take_drop_succ, align _]
  | move s i t =>
    obtain ⟨y,hy⟩ := get_move align ok
    simp only [attempt, Option.map_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    simp only [Selection.relabel, hy]
    cases s <;> cases t <;> cases u <;>
      simp [push, remove, prepend, Page.get, Page.set, List.eraseIdx_eq_take_drop_succ, align _]

def scan (l : Labels) (x : Id) : Mark :=
  ((l.get .left).idxOf? x).map (Side.left, ·) <|> ((l.get .right).idxOf? x).map (Side.right, ·)

theorem Tracks.scan (h : Tracks a l p) : Selection.scan l (.original a) = p := by
  have found (s : Side) (i : Nat) :
      (l.get s).idxOf? (.original a) = some i ↔ p = some (s, i) := by
    rw [List.idxOf?_eq_some_iff]
    constructor
    · rintro ⟨hi,he,_⟩
      exact (h s i).mp (List.getElem?_eq_some_iff.mpr ⟨hi,he⟩)
    · intro hp
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp ((h s i).mpr hp)
      refine ⟨hi,he,?_⟩
      intro j hj eq
      have hq := (h s j).mp (List.getElem?_eq_some_iff.mpr ⟨hj.trans hi,eq⟩)
      simp [hp, hj.ne'] at hq
  have absent (s : Side) (no : ∀ i, p ≠ some (s,i)) :
      (l.get s).idxOf? (.original a) = none := by
    cases eq : (l.get s).idxOf? (.original a) with
    | none => rfl
    | some i => exact False.elim (no i ((found s i).mp eq))
  cases p with
  | none => simp [Selection.scan, absent _ (by simp)]
  | some b =>
    obtain ⟨s,i⟩ := b
    cases s with
    | left => simp [Selection.scan, (found .left i).mpr rfl]
    | right => simp [Selection.scan, absent .left (by simp), (found .right i).mpr rfl]

variable (r : Adapter E A D B)

def select (s : State E m) (a : Address) : Mark :=
  if a.2 < (s.file.get a.1).index.val.info.count then some a else none

def follow (s : State E m × Mark) (q : Request E A D) : State E m × Mark :=
  let t := advance r s.1 q
  (t, if t.reply = .accepted then transport s.2 q.edit else s.2)

def reference (f : D → A → A) (s : Session E A × Labels) (q : Request E A D) :
    Session E A × Labels :=
  let t := step (plain f) s.1 q
  (t, if t.reply = .accepted then relabel s.2 s.1.revision q.edit else s.2)

structure Matches (a : Address) (s : State E m × Mark) (z : Session E A × Labels) : Prop where
  source : s.1.session = store r z.1
  aligned : Aligned z.2 z.1.page
  tracks : Tracks a z.2 s.2

theorem start (z : Session E A) (a : Address) :
    let s := load m (store r z)
    Matches r a (s, select s a) (z, label z.page) := by
  refine ⟨session_load _, fun t => by simp [label], ?_⟩
  rcases a with ⟨u,j⟩
  dsimp only [select]
  rw [((load m (store r z)).file.get u).index.property.correct.count]
  have size : ((load m (store r z)).file.get u).index.val.items.length =
      (z.page.get u).items.length := by
    change ((load m (store r z)).file.get u).index.rows.length = _
    cases u <;> simp [load, store, File.get, Page.map, Page.get, Region.map]
  rw [size]
  intro t i
  by_cases hi : i < (z.page.get t).items.length
  · simp only [label, Labels.get_both, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    by_cases hu : u = t
    · subst u
      split <;> simp <;> omega
    · split <;> simp [hu, Ne.symm hu]
  · have le : (z.page.get t).items.length ≤ i := Nat.le_of_not_lt hi
    have absent : ((label z.page).get t)[i]? = none :=
      List.getElem?_eq_none (by simpa [label] using le)
    rw [absent]
    split
    · simp
      rintro rfl rfl
      contradiction
    · simp

variable {r}

private theorem Matches.result {s : State E m × Mark} {z : Session E A × Labels}
    (law : Laws r change) (h : Matches r a s z) (q : Request E A D) :
    (advance r s.1 q).session = store r (step (plain change) z.1 q) ∧
    (advance r s.1 q).reply = (step (plain change) z.1 q).reply := by
  have eq : (advance r s.1 q).session = store r (step (plain change) z.1 q) := by
    rw [session_advance, h.source, law.step_store]
  exact ⟨eq, congrArg Session.reply eq⟩

theorem Matches.next {s : State E m × Mark} {z : Session E A × Labels}
    (law : Laws r change) (h : Matches r a s z) (q : Request E A D) :
    Matches r a (follow r s q) (reference change z q) := by
  obtain ⟨eq,reply⟩ := h.result law q
  constructor
  · exact eq
  · simp only [reference, step]
    split
    · cases ok : attempt (plain change) z.1.page q.edit with
      | none => exact h.aligned
      | some d => exact h.aligned.relabel ok _
    · exact h.aligned
  · simp only [reference, follow, reply, step]
    split
    · cases ok : attempt (plain change) z.1.page q.edit with
      | none => exact h.tracks
      | some d => exact h.tracks.relabel h.aligned ok _
    · exact h.tracks

theorem Matches.history {s : State E m × Mark} {z : Session E A × Labels}
    (law : Laws r change) (h : Matches r a s z) (qs : List (Request E A D)) :
    Matches r a (qs.foldl (follow r) s) (qs.foldl (reference change) z) := by
  induction qs generalizing s z with
  | nil => exact h
  | cons q _ ih => exact ih (h.next law q)

/-- A retrospective alternative. Keep accepted edits in order and
transport any initial selection later. Payloads are unused by transport. -/
def accepted (f : D → A → A) (z : Session E A) :
    List (Request E A D) → List (Edit E A D)
  | [] => []
  | q :: qs =>
    let t := step (plain f) z q
    let rest := accepted f t qs
    if t.reply = .accepted then q.edit :: rest else rest

theorem Matches.replay {s : State E m × Mark} {z : Session E A × Labels}
    (law : Laws r change) (h : Matches r a s z) (qs : List (Request E A D)) :
    (accepted change z.1 qs).foldl transport s.2 = (qs.foldl (follow r) s).2 := by
  induction qs generalizing s z with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ← ih (h.next law q)]
    have reply := (h.result law q).2
    simp only [accepted, reference, follow, reply]
    split <;> rfl

end Incremental.Selection

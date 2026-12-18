import Applications.Languages.RetainedSnapshot
import SquareKit.FiniteService

namespace LanguageWitnesses.ParserSession
open SquareKit.FiniteService

variable {P : Language Bool}

/-- The prepend function keeps derivative indices definitionally aligned.
Only cursors satisfying the all-suffix contract are admitted. -/
structure Cursor (p : Parser P) where
  prepend : List Bool → List Bool
  residual : Parser (fun v => P (prepend v))
  append : ∀ v, prepend v = prepend [] ++ v
  correct : ∀ v, residual.parse v = p.parse (prepend v)

variable {p : Parser P}

def start (p : Parser P) : Cursor p := ⟨id, p, fun _ => rfl, fun _ => rfl⟩

def Cursor.next (c : Cursor p) (a : Bool) : Cursor p where
  prepend v := c.prepend (a :: v)
  residual := c.residual.derive a
  append v := by rw [c.append (a :: v), c.append [a], List.append_assoc]; rfl
  correct v := c.correct (a :: v)

def Cursor.read (c : Cursor p) : Decision (P (c.prepend [])) := c.residual.nullable

theorem Cursor.read_eq (c : Cursor p) : c.read = p.parse (c.prepend []) := c.correct []

def feed (c : Cursor p) : List Bool → Cursor p
  | [] => c
  | a :: w => feed (c.next a) w

theorem feed_prefix (c : Cursor p) (w : List Bool) :
    (feed c w).prepend [] = c.prepend [] ++ w := by
  induction w generalizing c with
  | nil => exact (List.append_nil _).symm
  | cons a w ih =>
    rw [feed, ih]
    change c.prepend [a] ++ w = _
    rw [c.append [a], List.append_assoc]
    rfl

theorem partition (c : Cursor p) (ws : List (List Bool)) :
    ws.foldl feed c = feed c ws.flatten := by
  have add (s : Cursor p) (u v : List Bool) : feed s (u ++ v) = feed (feed s u) v := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => exact ih (s.next a)
  induction ws generalizing c with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons, ih, List.flatten_cons, add]

abbrev Answer (P : Language Bool) := Σ w, Decision (P w)

def check (w : List Bool) (a : Answer P) : Option (Decision (P w)) :=
  if h : a.1 = w then some (h ▸ a.2) else none

theorem checked (c : Cursor p) (w : List Bool) :
    check (c.prepend [] ++ w) ⟨(feed c w).prepend [], (feed c w).read⟩ =
      some (p.parse (c.prepend [] ++ w)) := by
  rw [Cursor.read_eq]
  have h := feed_prefix c w
  generalize (feed c w).prepend [] = v at h ⊢
  subst v
  simp [check]

inductive Request where
  | feedChunk (chunk : List Bool) (budget : Nat)
  | inspect
  | finish

inductive Status where
  | waiting
  | exhausted
  | finished
  deriving DecidableEq, Repr

structure Reply (P : Language Bool) where
  answer : Answer P
  unused : List Bool
  status : Status

/-- Finished sessions reject further consumption and return the whole chunk.
The caller owns unused input and chooses whether to offer it again. -/
def plan (closed : Bool) : Request → List Bool × List Bool × Status
  | .finish => ([], [], .finished)
  | .inspect => ([], [], if closed then .finished else .waiting)
  | .feedChunk w n =>
    if closed then ([], w, .finished)
    else (w.take n, w.drop n, if w.length ≤ n then .waiting else .exhausted)

/-- Reparse the accumulated word on every request. -/
def replay (p : Parser P) : Step (List Bool × Bool) Request (Reply P) :=
  fun (w,closed) i =>
    let (xs,ys,t) := plan closed i
    let v := w ++ xs
    (⟨⟨v,p.parse v⟩, ys, t⟩, v, decide (t = .finished))

def serve (p : Parser P) : Step (Cursor p × Bool) Request (Reply P) :=
  fun (c,closed) i =>
    let (xs,ys,t) := plan closed i
    let d := feed c xs
    (⟨⟨d.prepend [],d.read⟩, ys, t⟩, d, decide (t = .finished))

def view (s : Cursor p × Bool) := (s.1.prepend [], s.2)

private theorem pack (c : Cursor p) (w : List Bool) :
    (⟨(feed c w).prepend [], (feed c w).read⟩ : Answer P) =
      ⟨c.prepend [] ++ w, p.parse (c.prepend [] ++ w)⟩ := by
  rw [Cursor.read_eq]
  exact congrArg (fun v => (⟨v, p.parse v⟩ : Answer P)) (feed_prefix c w)

theorem local_square (p : Parser P) : Square (serve p) (replay p) view := by
  rintro ⟨c,b⟩ i
  simp only [serve, replay, view, Prod.map, id_eq, pack, feed_prefix]
  rfl

/-- Re-offer the returned suffix to finish a single active chunk. -/
theorem resume (c : Cursor p) (w : List Bool) (n : Nat) :
    let r := serve p (c,false) (.feedChunk w n)
    (serve p r.2 (.feedChunk r.1.unused w.length)).2 = (feed c w,false) := by
  have h := partition c [w.take n, w.drop n]
  simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.take_append_drop] at h
  have l : (w.drop n).length ≤ w.length := by simp
  by_cases e : w.length ≤ n <;>
    simp [serve, plan, e, List.take_of_length_le l, h]

theorem histories (s : Cursor p × Bool) (is : List Request) :
    run (replay p) (view s) is = Prod.map id view (run (serve p) s is) :=
  cuts (local_square p) s is

theorem behavior (p : Parser P) :
    unfoldAt (replay p) ∘ view = unfoldAt (serve p) :=
  coinduct (local_square p)

theorem snapshot (c : Cursor p) (n : Nat) (h : (c.prepend []).length ≤ n) :
    (RetainedSnapshot.build p n).1.lookup (c.prepend []) h = c.read :=
  (RetainedSnapshot.lookup_build p n _ h).trans c.read_eq.symm

/-- A negative decision at the current word does not quantify over suffixes. -/
def Dead (c : Cursor p) : Prop := ∀ v, (c.residual.parse v).test = false

theorem dead_iff (c : Cursor p) :
    Dead c ↔ ∀ v, (p.parse (c.prepend [] ++ v)).test = false := by
  unfold Dead
  constructor <;> intro h v <;> specialize h v
  · rw [c.correct, c.append v] at h
    exact h
  · rw [c.correct, c.append v]
    exact h

end LanguageWitnesses.ParserSession

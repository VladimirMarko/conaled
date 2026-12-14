import Applications.Incremental.Future

/-! Structured edits of a line language for scoped stamps. A record starts
with one opcode. Its entire remaining text belongs to that occurrence. -/
namespace StyleRepair

inductive Op where
  | stamp | blue | named | theme | call
  deriving DecidableEq, Repr

inductive Token where
  | stamp | upper | blue | named | theme | call
  deriving DecidableEq, Repr

def Token.op : Token → Op
  | .stamp | .upper => .stamp
  | .blue => .blue
  | .named => .named
  | .theme => .theme
  | .call => .call

def canonical : Op → Token
  | .stamp => .stamp
  | .blue => .blue
  | .named => .named
  | .theme => .theme
  | .call => .call

structure Line where
  token : Token
  comment : List Char
  deriving DecidableEq, Repr

def Line.text (l : Line) : String :=
  let c := match l.token with
    | .stamp => 's' | .upper => 'S' | .blue => 'b'
    | .named => 'x' | .theme => 't' | .call => 'c'
  String.ofList (c :: l.comment)

def parse (s : String) : Option Line :=
  match s.toList with
  | 's' :: cs => some ⟨.stamp, cs⟩
  | 'S' :: cs => some ⟨.upper, cs⟩
  | 'b' :: cs => some ⟨.blue, cs⟩
  | 'x' :: cs => some ⟨.named, cs⟩
  | 't' :: cs => some ⟨.theme, cs⟩
  | 'c' :: cs => some ⟨.call, cs⟩
  | _ => none

theorem parse_text (l : Line) : parse l.text = some l := by
  cases l with | mk t cs => cases t <;> simp [parse, Line.text]

theorem text_parse {s : String} {l : Line} (h : parse s = some l) : l.text = s := by
  unfold parse at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst l; apply String.toList_inj.mp; simp_all [Line.text]

def view (ls : List Line) := ls.map fun l => l.token.op

def revise (old : Option Line) (op : Op) : Line :=
  match old with
  | none => ⟨canonical op, []⟩
  | some l => if l.token.op = op then l else ⟨canonical op, l.comment⟩

theorem revise_same (l : Line) : revise (some l) l.token.op = l := by simp [revise]

theorem revise_op (l : Option Line) (op : Op) : (revise l op).token.op = op := by
  have h : (canonical op).op = op := by cases op <;> rfl
  cases l with
  | none => exact h
  | some l => simp only [revise]; split <;> assumption

def positional : List Line → List Op → List Line
  | _, [] => []
  | ls, op :: ops => revise ls.head? op :: positional ls.tail ops

theorem positional_exact (ls : List Line) : positional ls (view ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact congrArg₂ List.cons (revise_same l) ih

theorem positional_view (ls : List Line) (ops : List Op) : view (positional ls ops) = ops := by
  induction ops generalizing ls with
  | nil => rfl
  | cons op ops ih => exact congrArg₂ List.cons (revise_op _ _) (ih ls.tail)

/-- Output order is request order. Omissions delete, fresh entries insert.
An index is meaningful only against the exact snapshot in the request. -/
abbrev Request := List (Option Nat × Op)

def align (ls : List Line) (p : Option Nat × Op) :=
  revise (p.1.bind fun i => ls[i]?) p.2

def linked (base live : List Line) (r : Request) : Except String (List Line) :=
  let ids := r.filterMap Prod.fst
  if base ≠ live then .error "stale"
  else if ¬ids.Nodup then .error "duplicate"
  else if ids.any (· ≥ live.length) then .error "missing"
  else .ok (r.map (align live))

theorem aligned_view (ls : List Line) (r : Request) :
    view (r.map (align ls)) = r.map Prod.snd := by
  simp [view, List.map_map, Function.comp_def, align, revise_op]

theorem linked_view {base live out : List Line} {r : Request}
    (h : linked base live r = .ok out) : view out = r.map Prod.snd := by
  simp only [linked] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact aligned_view _ _

theorem retain {ls : List Line} {i : Nat} {l : Line} (h : ls[i]? = some l) :
    (align ls (some i, l.token.op)).text = l.text := by
  simp [align, h, revise_same]

def source : List Line := [⟨.upper, " # title".toList⟩, ⟨.stamp, " # body".toList⟩]
def move : Request := [(some 1, .stamp), (some 0, .blue)]
def moved := move.map (align source)
def human : List Line := [⟨.upper, " # revised".toList⟩, source[1]]

example : ["S # title", "s # body"].mapM parse = some source := by decide
example : (positional [] (view source)).map Line.text = ["s", "s"] := by decide
example : positional source (view source) = source := positional_exact _
example : linked source source move = .ok moved := by rfl
example : view moved = [.stamp, .blue] :=
  linked_view (base := source) (live := source) (r := move) rfl
example : moved.map Line.text = ["s # body", "b # title"] := by decide
example : (positional source (view moved)).map Line.text = ["S # title", "b # body"] := by decide
example : view (positional source (view moved)) = view moved := positional_view _ _
example : linked source human move = .error "stale" := by rfl
example : linked human human move = .ok [source[1], ⟨.blue, " # revised".toList⟩] := by rfl
example : linked source source [(some 0, .stamp), (some 0, .stamp)] = .error "duplicate" := by rfl
example : linked source source [(some 2, .stamp)] = .error "missing" := by rfl

def insertDelete : Request := [(none, .theme), (some 0, .stamp)]
example : linked source source insertDelete = .ok [⟨.theme, []⟩, source[0]] := by rfl

theorem reparse (ls : List Line) : (ls.map Line.text).mapM parse = some ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [List.mapM_cons, parse_text, ih]

def unchanged : Request := [(some 0, .stamp), (some 1, .stamp)]
def swap : Request := [(some 1, .stamp), (some 0, .stamp)]

example : linked source source unchanged = .ok source := by rfl
example : view (swap.map (align source)) = view source ∧
    swap.map (align source) ≠ source := by decide
example : (swap.map (align source)).map Line.text = ["s # body", "S # title"] := by decide
example : linked source source [] = .ok [] := by rfl
example : (positional source (insertDelete.map Prod.snd)).map Line.text =
    ["t # title", "s # body"] := by decide
example : (positional [] (insertDelete.map Prod.snd)).map Line.text = ["t", "s"] := by decide
example : (positional [] (move.map Prod.snd)).map Line.text = ["s", "b"] := by decide

open Incremental.Future

/-- Inspect the first record after moving the requested record to the front.
A missing link clears the display and preserves the document for retry. -/
def focus {A : Type} (s : List A × Option A) (i : Nat) : List A × Option A :=
  match s.1[i]? with
  | none => (s.1, none)
  | some a => (a :: (s.1.take i ++ s.1.drop (i + 1)), some a)

def forget (s : List Line × Option Line) : List Op × Option Op :=
  (view s.1, s.2.map fun l => l.token.op)

theorem forget_focus (s : List Line × Option Line) (i : Nat) :
    forget (focus s i) = focus (forget s) i := by
  simp only [focus, forget, view, List.getElem?_map]
  cases s.1[i]? <;> simp [List.map_take, List.map_drop]

/-- Keeping just the abstract records and display suffices for this consumer. -/
theorem abstract_stable : Stable focus (Prod.snd ∘ forget) forget := by
  refine Stable.pullback (advance := focus) (save := id) (out := Prod.snd) ?_ forget_focus
  exact ⟨fun _ _ h => congrArg Prod.snd h, fun i _ _ h => congrArg (fun s => focus s i) h⟩

def leftDoc : List Line × Option Line := (source, none)
def rightDoc : List Line × Option Line := (swap.map (align source), none)

example : answers focus (Prod.snd ∘ forget) leftDoc =
    answers focus (Prod.snd ∘ forget) rightDoc := abstract_stable.least rfl

example : leftDoc.2 = rightDoc.2 ∧
    answers focus Prod.snd leftDoc [1] ≠ answers focus Prod.snd rightDoc [1] := by decide

example : (focus leftDoc 1).2 ≠ (focus (source.take 1, none) 1).2 ∧
    (focus (focus (source.take 1, none) 1) 0).2 = some source[0] := by decide

/-- Retaining both local least summaries can be excessive globally.
The upstream display includes the comment, the final display drops it. -/
def both (s : List Line × Option Line) :=
  (answers focus Prod.snd s, answers focus Prod.snd (forget s))

theorem local_minima :
    Stable focus (Prod.snd ∘ forget) both ∧
    ¬Refines (answers focus (Prod.snd ∘ forget)) both := by
  constructor
  · have h := stable_answers (@focus Line) Prod.snd
    have k := (stable_answers (@focus Op) Prod.snd).pullback forget_focus
    exact ⟨fun _ _ eq => k.read (congrArg Prod.snd eq), fun i _ _ eq =>
      Prod.ext (h.next i (congrArg Prod.fst eq)) (k.next i (congrArg Prod.snd eq))⟩
  · intro h
    have he := h (s := leftDoc) (t := rightDoc) (abstract_stable.least rfl)
    exact (by decide : answers focus Prod.snd leftDoc [1] ≠ answers focus Prod.snd rightDoc [1])
      (congrFun (congrArg Prod.fst he) [1])

/-- The style control from #989. A single future stamp recovers the
incoming style even when no marks are yet visible. -/
def stamp (d : List Bool × Bool) (_ : Unit) := (d.1 ++ [d.2], d.2)

example : ¬Stable stamp Prod.fst Prod.fst := by
  intro h
  have eq := h.least (s := ([], false)) (t := ([], true)) rfl
  exact (by decide : [false] ≠ [true]) (congrFun eq [()])

-- Reopen the changed text and issue new links only after inspection.
example : ["S # revised", "s # body"].mapM parse = some human := by decide
example : (move.map (align source)).map Line.text ≠ (move.map (align human)).map Line.text :=
  by decide

example : (moved.map Line.text).mapM parse = some moved := reparse _
example : (align source (some 1, .stamp)).text = "s # body" :=
  retain (l := source[1]) (by rfl)
example : (positional source (view moved)).map Line.text ≠ moved.map Line.text := by decide

end StyleRepair

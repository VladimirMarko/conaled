import Applications.Incremental.PostingQuery
import Examples.StyleDiagnostic

/-! An opt-in reading of named style lines. On x:α, use the single
scalar after the colon as the name. Remaining text is still comment. -/
namespace StyleRepair.TextEdit.Names
open Incremental.Cursor Incremental.Postings

abbrev Scope := List (Char × Bool)
abbrev Key := Option Char

def name (l : Line) :=
  match l.comment with
  | ':' :: c :: _ => c
  | _ => 'x'

def resolve (env : Scope) (header : Linked.Binding) (c : Char) :=
  env.lookup c <|> if c = 'x' then header else none

def format : Format Line Key where
  payload l := l.text.utf8ByteSize
  key l :=
    match l.token with
    | .upper => some none
    | .named => some (some (name l))
    | _ => none

def enabled (env : Scope) (header : Linked.Binding) : Key → Bool
  | none => true
  | some c => (resolve env header c).isNone

def problem : Key → Problem
  | none => .oldSpelling
  | some _ => .unbound

def report (env : Scope) (header : Linked.Binding) (n : Nat) (ls : List Line) :=
  flat Linked.Cursor.layout n (ls.map fun l => Linked.build (resolve env header (name l)) l)

def render (r : Option (Nat × Key)) := r.map fun p => (p.1,problem p.2)

private theorem events (env : Scope) (header : Linked.Binding) (l : Line) :
    Linked.Cursor.layout.events (Linked.build (resolve env header (name l)) l) =
      ((format.key l).filter (enabled env header)).toList.map problem := by
  rw [← Window.Diagnostic.events_eq]
  cases l with
  | mk t cs =>
    cases t <;> try rfl
    cases h : resolve env header (name ⟨.named,cs⟩) <;>
      simp [Window.Diagnostic.events,format,Option.filter,enabled,h,problem]

theorem scan_eq (env : Scope) (header : Linked.Binding) (k n : Nat) (ls : List Line) :
    render (scan k (enabled env header) format n ls) = first k (report env header n ls) := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih =>
    rw [scan,report,List.map_cons,flat,events]
    change _ = first k (_ ++ report env header (n + format.width l) ls)
    cases (format.key l).filter (enabled env header) with
    | none => exact ih _
    | some a =>
      have rest := ih (n + format.width l)
      by_cases e : k ≤ n
      · simp [first,e,render]
      · simp [first,e] at rest ⊢
        exact rest

def answer (t : Table Key) (env : Scope) (header : Linked.Binding) (k : Nat) :=
  render (Incremental.Postings.query k (enabled env header) t)

theorem answer_eq {t : Table Key} {ls : List Line} (h : Exact format 2 ls t)
    (env : Scope) (header : Linked.Binding) (k : Nat) :
    answer t env header k = first k (report env header 2 ls) := by
  rw [answer,h.query_eq,scan_eq]

theorem equivalent (s t : Scope) (a b : Linked.Binding) :
    (∀ ls k, first k (report s a 2 ls) = first k (report t b 2 ls)) ↔
      ∀ c, (resolve s a c).isSome = (resolve t b c).isSome := by
  constructor
  · intro e c
    specialize e [⟨.named,[':',c]⟩] 2
    simp only [report,List.map_cons,List.map_nil,flat,← Window.Diagnostic.events_eq,name] at e
    cases h : resolve s a c <;> cases g : resolve t b c <;> first | rfl | simp [h,g,Window.Diagnostic.events,first] at e
  · intro e ls k
    have same : enabled s a = enabled t b := by
      funext x
      cases x with
      | none => rfl
      | some c =>
        specialize e c
        simp only [enabled]
        cases h : resolve s a c <;> cases g : resolve t b c <;> first | rfl | simp [h,g] at e
    rw [← scan_eq,← scan_eq,same]

def change (env : Scope) (c : Char) (v : Option Bool) : Scope :=
  (v.toList.map (c,·)) ++ env.filter (fun p => p.1 != c)

theorem resolve_other (env : Scope) (header : Linked.Binding) (c d : Char) (v : Option Bool)
    (ne : d ≠ c) : resolve (change env c v) header d = resolve env header d := by
  have eq : (env.filter (fun p => p.1 != c)).lookup d = env.lookup d := by
    induction env with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | mk a y =>
        by_cases e : a = c
        · subst a; simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih]
        · simp [List.lookup,e,ih]
  cases v <;> simp [resolve,change,eq,List.lookup,beq_eq_false_iff_ne.mpr ne]

end StyleRepair.TextEdit.Names

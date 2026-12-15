import Choice
import Expand

namespace AuthorSource
open Auxiliary SquareKit.Internal

def focus : List Side → E → Option E
  | [], e => some e
  | .body :: p, .lam _ b => focus p b
  | .fn :: p, .app f _ => focus p f
  | .arg :: p, .app _ a => focus p a
  | _, _ => none

def localTerm : List Side → List String → Term → Option (List String × Term)
  | [], xs, t => some (xs, t)
  | .body :: p, xs, .lam x _ b => localTerm p (x :: xs) b
  | .fn :: p, xs, .app f _ => localTerm p xs f
  | .arg :: p, xs, .app _ a => localTerm p xs a
  | _, _, _ => none

theorem lookup_resolves {g xs t e} (h : Resolves g xs t e) (nd : xs.Nodup)
    (p : List Side) :
    (localTerm p xs t).bind (fun ⟨ys,u⟩ => resolve g ys u) = focus p e := by
  induction p generalizing xs t e with
  | nil => exact h.complete nd
  | cons s p ih =>
    cases s <;> cases h <;> try rfl
    · exact ih (by assumption) nd
    · exact ih (by assumption) nd
    · rename_i ok _ body
      exact ih body (List.nodup_cons.mpr ⟨ok.1, nd⟩)

open Lean

structure Demand where
  path : List Side
  expected : E
  owners : List (Nat × String) := []

def Demand.met (d : Demand) (g : Globals) (t : AuthorSource.Term) : Bool :=
  match localTerm d.path [] t with
  | none => false
  | some (xs, u) =>
    d.owners.all (fun (i,x) => decide (xs[i]? = some x)) &&
    decide (resolve g xs u = some d.expected)

def satisfiesAt (n : Name) (ds : List Demand) : Globals → List Entry → Bool
  | _, [] => false
  | g, e :: es =>
    if e.key.2 = n then
      match e with
      | .declare _ true _ (some t) => ds.all fun d => d.met g t
      | _ => false
    else satisfiesAt n ds (e.key :: g) es

/-- The ordered source context carries labels erased by the installed projection. -/
def Occurs (n : Name) (es : List Entry) (d : Demand) : Prop :=
  ∃ x ty t xs u, Entry.declare x true ty (some t) ∈ es ∧
    (Entry.declare x true ty (some t)).key.2 = n ∧
    localTerm d.path [] t = some (xs, u) ∧
    ∀ pair ∈ d.owners, xs[pair.1]? = some pair.2

theorem installation {base env g es n ds} (h : Corresponds base env g es)
    (sel : satisfiesAt n ds g es = true) (d : Demand) (mem : d ∈ ds) :
    Occurs n es d ∧ (select env n).bind (focus d.path) = some d.expected := by
  induction h with
  | nil => contradiction
  | @cons g e es _ acc _ ih =>
    unfold satisfiesAt at sel
    split at sel
    next =>
      obtain ⟨a, ha, proof⟩ := acc
      cases e with
      | use => contradiction
      | declare x b ty body =>
        cases b <;> cases body <;> try contradiction
        obtain ⟨supp, _, v, hv, w, hw, resolved⟩ := proof
        subst n
        dsimp only at sel
        have ok := List.all_eq_true.mp sel d mem
        have link := lookup_resolves resolved .nil d.path
        unfold Demand.met at ok
        split at ok
        · contradiction
        next xs u eq =>
          refine ⟨⟨x, ty, _, xs, u, .head _, rfl, eq, ?_⟩, ?_⟩
          · intro pair hp
            exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 pair hp)
          simp only [Entry.key] at ha ⊢
          simp [select, ha, supp, hv, hw, guard]
          rw [eq] at link
          exact link.symm.trans (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)
    next =>
      obtain ⟨⟨x, ty, t, xs, u, he, rest⟩, eq⟩ := ih sel
      exact ⟨⟨x, ty, t, xs, u, .tail _ he, rest⟩, eq⟩

/-- Apply an approval to the exact parsed draft, including its omitted slots. -/
def checkSelection (approved : ByteArray) (base env : Snapshot)
    (draft full : List Entry) (n : Name) (ds : List Demand) : Bool :=
  decide (readFile approved = some draft) && (inspect base env draft full).isNone &&
  !ds.isEmpty && satisfiesAt n ds [] full

theorem selection_sound {approved base env draft full n ds}
    (ok : checkSelection approved base env draft full n ds = true) :
    readFile approved = some draft ∧ Expansion draft full ∧ Corresponds base env [] full ∧
    ∀ d ∈ ds, Occurs n full d ∧ (select env n).bind (focus d.path) = some d.expected := by
  simp only [checkSelection, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨same, check⟩, _⟩, selected⟩ := ok
  obtain ⟨e, h⟩ := inspect_sound check
  exact ⟨same, e, h, installation h selected⟩

end AuthorSource

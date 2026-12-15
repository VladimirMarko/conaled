import Match
import Capture

namespace Auxiliary
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

/-- Check the first source entry at this key, using preceding keys for resolution. -/
def atSite (env : Snapshot) (n : Name) (ps : List Permit) : Globals → List Entry → Bool
  | _, [] => false
  | g, e :: es =>
    if e.key.2 = n then
      match e, env n with
      | .declare _ false ty (some t), some (.defnInfo d) =>
        supports false n (.defnInfo d) && matchesTerm g ty d.type && test g env ps t d.value
      | _, _ => false
    else atSite env n ps (e.key :: g) es

inductive Requested (n : Name) : Globals → List Entry → Globals → AuthorSource.Term → AuthorSource.Term → Prop where
  | here (eq : (Entry.declare label false ty (some t)).key.2 = n) :
      Requested n g (.declare label false ty (some t) :: rest) g ty t
  | skip (ne : e.key.2 ≠ n) (h : Requested n (e.key :: g) rest g' ty t) :
      Requested n g (e :: rest) g' ty t

theorem atSite_sound {env n ps g es} (ok : atSite env n ps g es = true) :
    ∃ g' ty t d x y, Requested n g es g' ty t ∧ env n = some (.defnInfo d) ∧
      supports false n (.defnInfo d) = true ∧ Reflects g' ty d.type ∧
      Resolves g' [] t x ∧ CoreSyntax.Expr.ofLean d.value = some y ∧ Trace g' env ps y x := by
  induction es generalizing g with
  | nil => contradiction
  | cons e es ih =>
    unfold atSite at ok
    split at ok
    next eq =>
      split at ok
      next label ty t d he hd =>
        simp only [Bool.and_eq_true] at ok
        obtain ⟨x,y,r,s,u⟩ := test_sound ok.2
        exact ⟨_,_,_,_,_,_,.here eq, hd, ok.1.1, matchesTerm_sound ok.1.2, r,s,u⟩
      · contradiction
    next ne =>
      obtain ⟨a,b,c,d,x,y,h,j⟩ := ih ok
      exact ⟨a,b,c,d,x,y,.skip ne h,j⟩

def locate : List Side → E → Option Name
  | [], .const n [] | [], .app (.const n []) (.bvar 0) => some n
  | .body :: ds, .lam _ t => locate ds t
  | .fn :: ds, .app f _ => locate ds f
  | .arg :: ds, .app _ x => locate ds x
  | _, _ => none

end Auxiliary

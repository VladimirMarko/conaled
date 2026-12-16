import UseTable

namespace NamedRows
open Lean SquareKit.Internal.GraphArtifactEquality AuthorSource

def argScope : Nat → Expr
  | 0 => mkConst `SquareKit.Author.Letter
  | n+1 => mkApp (mkConst `AuthorText.user_More) (argScope n)

/-- Reconstruct the expected source index, including nested inline constructors. -/
def index : {n : Nat} → Node n → Expr
  | _, .use id => mkConst id
  | _, .input b => mkApp2 (mkConst `AuthorText.user_ref) (argScope 0)
      (mkConst (if b then `SquareKit.Author.blue else `SquareKit.Author.red))
  | n+1, .here => mkApp (mkConst `AuthorText.user_here) (argScope n)
  | n+1, .outer x => mkApp2 (mkConst `AuthorText.user_outer) (argScope n) (index x)
  | n, .cat x y => mkApp3 (mkConst `AuthorText.user_cat) (argScope n) (index x) (index y)
  | n, .bind x y => mkApp3 (mkConst `AuthorText.user_local) (argScope n) (index x) (index y)

def expected : {n : Nat} → Node n → Expr
  | _, .use id => mkConst (target id)
  | _, .input b => mkApp (mkConst `NamedTrial.input) (toExpr b)
  | n+1, .here => mkApp (mkConst `NamedTrial.here) (toExpr n)
  | n+1, .outer x => mkApp3 (mkConst `NamedTrial.outer) (toExpr n) (index x) (expected x)
  | n, .cat x y => mkApp5 (mkConst `NamedTrial.cat) (toExpr n) (index x) (index y)
      (expected x) (expected y)
  | n, .bind x y => mkApp5 (mkConst `NamedTrial.bind) (toExpr n) (index x) (index y)
      (expected x) (expected y)

def requests (rs : List Row) : List (Name × Expr) :=
  rs.map (fun r => (target r.name, expected r.expr)) ++
  [(`chosen, mkApp3 (mkConst `NamedTrial.Link.tree) (toExpr (0 : Nat)) (mkConst root) (mkConst (target root))),
   (`SuppliedLaw.plan, mkApp2 (mkConst `ScopedFamily.Plan.mk) (mkConst `chosen)
      (mkApp (mkConst `ScopedFamily.quoteHandler) (mkConst `AuthorText.user_active))),
   (`SuppliedLaw.recovered, mkApp2 (mkConst `SuppliedLaw.derive) (mkConst `AuthorText.user_active)
      (mkConst `AuthorText.user_activeLaw))]

def agrees (s : Snapshot) (query : Name × Expr) : Bool :=
  match s query.1 with
  | some (.defnInfo d) => exprEq d.value query.2
  | some (.thmInfo d) => exprEq d.value query.2
  | _ => false

theorem value_of_agrees {s : Snapshot} {n e} (h : agrees s (n,e) = true) :
    (s n).bind (·.value? true) = some e := by
  unfold agrees at h
  simp only at h
  split at h <;> try contradiction
  all_goals
    rename_i d eq
    rw [eq]
    exact congrArg some (exprEq_sound h)

end NamedRows

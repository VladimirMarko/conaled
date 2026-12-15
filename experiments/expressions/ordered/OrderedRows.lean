import UseTable

namespace OrderedRows
open NamedRows Lean

def proofName (id : Name) := "RowProofs." ++ (target id).toString

def evidence : {n : Nat} → Node n → String
  | _, .use id => proofName id
  | _, .input _ => "True.intro"
  | _, .here => "True.intro"
  | _, .outer t => evidence t
  | _, .cat x y => s!"⟨{evidence x}, {evidence y}⟩"
  | _, .bind x y => s!"⟨{evidence x}, {evidence y}⟩"

def emit (rs : List Row) : String := Id.run do
  let mut code := "import Link\nimport ReadPlan\n"
  let mut book := "def catalogue : Ordered.Book\n"
  let mut proofs := ""
  for r in rs, id in [:rs.length] do
    let k := target r.name
    code := code ++ s!"def {k} : NamedTrial.Link {r.depth} {r.name} := @NamedTrial.cacheRow {r.depth} _ {id} {term r.expr}\n"
    book := book ++ s!"  | {id} => ⟨{r.depth}, {k}.tree⟩\n"
    proofs := proofs ++ s!"theorem {proofName r.name} : {k}.needs catalogue := ⟨rfl, {evidence r.expr}⟩\n"
  return code ++ s!"def chosen : ScopedFamily.Tree 0 := {target root} |>.tree\n" ++
    book ++ "  | _ => ⟨0,.input false⟩\n" ++ proofs

def unwrap (r : Row) (id : Nat) (e : Expr) : Except String Expr := do
  let .app (.app (.app (.app (.const `NamedTrial.cacheRow []) depth) _) key) b := e |
    throw s!"{r.name} missing cache"
  unless depth == toExpr r.depth && key == toExpr id do throw s!"{r.name} key"
  return b

def verify := verifyWith unwrap

import Examples.ScriptSyntax

/-! A named proof has two endpoints and a derivation in the original equational
calculus. A map must supply a proof for every axiom, including unused ones. -/
namespace SquareKit.FiniteTheory.Script
open FirstOrderCompiler Equation
variable {σ τ : Vocabulary}

abbrev Axioms (σ : Vocabulary) := List (LawFile.Law σ)
abbrev Key (a : Axioms σ) := Fin a.length

def theory (a : Axioms σ) (k : Key a) := (a.get k).equation

structure Done (a : Axioms σ) where
  lhs : Program σ
  rhs : Program σ
  proof : Proof (theory a) (equate lhs rhs)

variable {a : Axioms σ} {b : Axioms τ}

def axiomAt (a : Axioms σ) (k : Key a) : Done a :=
  ⟨(a.get k).lhs,(a.get k).rhs,zero (.law k)⟩

def initial (a : Axioms σ) : Entries (Done a) :=
  List.ofFn fun k : Key a => ((a.get k).name,axiomAt a k)

def Done.swap (d : Done a) : Done a :=
  ⟨d.rhs,d.lhs,one (.symm _ _) d.proof⟩

def Done.atTerms (d : Done a) (x v : Program σ) : Done a :=
  ⟨substitute d.lhs x v,substitute d.rhs x v,
    one (.inst _ _ (Term.Sub.pair (Term.Sub.pair Term.Sub.terminal x) v)) d.proof⟩

def mismatch (u w : Program σ) :=
  s!"expected {Translation.display u}, got {Translation.display w}"

def Done.join (d e : Done a) : Except String (Done a) :=
  match same d.rhs e.lhs with
  | .isTrue h =>
    .ok ⟨d.lhs,e.rhs,two (.trans d.lhs d.rhs e.rhs) d.proof
      (show Proof (theory a) (equate d.rhs e.rhs) from h.symm ▸ e.proof)⟩
  | .isFalse _ => .error (mismatch d.rhs e.lhs)

def Done.asProof (d : Done a) (u w : Program σ) :
    Except String (Proof (theory a) (equate u w)) :=
  match same d.lhs u, same d.rhs w with
  | .isTrue h, .isTrue k => .ok (h ▸ k ▸ d.proof)
  | .isFalse _, _ => .error (mismatch u d.lhs)
  | _, .isFalse _ => .error (mismatch w d.rhs)

/-- Accumulate one checked image per declaration in file order. -/
def collect : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → Except String (α i)) → Except String (∀ i, α i)
  | 0, _, _ => .ok (fun i => Fin.elim0 i)
  | n+1, α, f => do
    let head ← f 0
    let tail ← collect (α := fun i : Fin n => α i.succ) fun i => f i.succ
    return Fin.cases head tail

abbrev MapProof (a : Axioms σ) (b : Axioms τ) (i : Translation.MapOf σ τ) :=
  ∀ k, Proof (theory b) (image i (theory a k))

def Done.via (d : Done a) (i : Translation.MapOf σ τ) (h : MapProof a b i) : Done b :=
  ⟨Interpretation.translate i d.lhs,Interpretation.translate i d.rhs,
    (proofMap i h).map _ d.proof⟩

def Done.uses (d : Done a) : List String :=
  (used d.proof).map fun k => (a.get k).name

def laws (σ : Vocabulary) :
    Nat → Axioms σ → List Row → Except String (Axioms σ × List Row)
  | fuel+1, acc, ["law",name] :: rest => do
    let (law,rest) ← LawFile.readOne σ (["law",name] :: rest)
    if acc.any (·.name == name) then throw s!"duplicate law {name}"
    laws σ fuel (law :: acc) rest
  | _, acc, rs => pure (acc.reverse,rs)

/-- Only previous steps are visible. Each clause consumes at least one row. -/
def steps {a : Axioms σ} :
    Nat → Entries (Done a) → List Row → Except String (Entries (Done a) × List Row)
  | fuel+1, env, ["reverse",name,prev] :: rs => do
    steps fuel (← FiniteTheory.insert env name (← fetch env prev).swap) rs
  | fuel+1, env, ["chain",name,left,right] :: rs => do
    let d ← (← fetch env left).join (← fetch env right)
    steps fuel (← FiniteTheory.insert env name d) rs
  | fuel+1, env, ["instantiate",name,prev] :: rs => do
    let (x,rs) ← readProgram σ rs
    let (v,rs) ← readProgram σ rs
    let d := (← fetch env prev).atTerms x v
    steps fuel (← FiniteTheory.insert env name d) rs
  | _, env, rs => pure (env,rs)

structure Stage (σ : Vocabulary) where
  axioms : Axioms σ
  proofs : Entries (Done axioms)

def stage (σ : Vocabulary) (rs : List Row) : Except String (Stage σ × List Row) := do
  let (a,rs) ← laws σ rs.length [] rs
  let (env,rs) ← steps rs.length (initial a) rs
  return (⟨a,env⟩,rs)

def references (a : Axioms σ) : List Row → Except String (Entries String)
  | [] => pure []
  | ["send",name,proof] :: rs => do
    unless a.any (·.name == name) do throw s!"undeclared axiom {name}"
    FiniteTheory.insert (← references a rs) name proof
  | _ => throw "expected send AXIOM PROOF"

def certifyOne (a : Axioms σ) (b : Stage τ) (i : Translation.MapOf σ τ)
    (refs : Entries String) (k : Key a) :
    Except String (Proof (theory b.axioms) (image i (theory a k))) := do
  let law := a.get k
  let d ← fetch b.proofs (← fetch refs law.name)
  d.asProof (Interpretation.translate i law.lhs) (Interpretation.translate i law.rhs)

def certifyAll (a : Axioms σ) (b : Stage τ) (i : Translation.MapOf σ τ) (rs : List Row) :
    Except String (MapProof a b.axioms i) := do
  let refs ← references a rs
  collect (certifyOne a b i refs)

structure Chain (j : Translation.Job) where
  source : Stage j.source
  middle : Stage j.middle
  target : Stage j.target
  first : List Row
  second : List Row

def read (j : Translation.Job) (rs : List Row) : Except String (Chain j) := do
  let (a,["middle"] :: rs) ← stage j.source rs | throw "expected middle"
  let (b,["target"] :: rs) ← stage j.middle rs | throw "expected target"
  let (c,["first"] :: rs) ← stage j.target rs | throw "expected first"
  let [f,g] := rs.splitOn ["second"] | throw "expected second"
  return ⟨a,b,c,f,g⟩

end SquareKit.FiniteTheory.Script

import SquareKit.FirstOrderReduction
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

/-- Two paths from the requested image and two from the cited equation.
Each pair of corresponding endpoints must reach the same typed term. -/
structure Plan where
  lhs : List String
  rhs : List String
  fromLeft : List String
  fromRight : List String

def Plan.tokens (p : Plan) : List String :=
  p.lhs ++ ["/"] ++ p.rhs ++ ["/"] ++ p.fromLeft ++ ["/"] ++ p.fromRight

/-- Compose the structural steps and the original proof, keeping the
requested equation as the conclusion. -/
def Done.align (d : Done a) (u w : Program σ) (p : Plan) :
    Except String (Proof (theory a) (equate u w)) := do
  let l ← Reduction.replay (theory a) u p.lhs
  let r ← Reduction.replay (theory a) w p.rhs
  let x ← Reduction.replay (theory a) d.lhs p.fromLeft
  let y ← Reduction.replay (theory a) d.rhs p.fromRight
  let mid : Done a := ⟨x.out, y.out, two (.trans _ d.rhs _)
    (two (.trans _ d.lhs _) (one (.symm _ _) x.proof) d.proof) y.proof⟩
  let k ← mid.asProof l.out r.out
  return two (.trans u r.out w)
    (two (.trans u l.out r.out) l.proof k) (one (.symm _ _) r.proof)

def Done.suggest (d : Done a) (u w : Program σ) (fuel : Nat) : Except String Plan := do
  let plan : Plan := ⟨← Reduction.suggest (theory a) u fuel,
    ← Reduction.suggest (theory a) w fuel, ← Reduction.suggest (theory a) d.lhs fuel,
    ← Reduction.suggest (theory a) d.rhs fuel⟩
  let _ ← d.align u w plan
  return plan

abbrev Selection := String × Option Plan

def references (a : Axioms σ) : List Row → Except String (Entries Selection)
  | [] => pure []
  | row :: rs => do
    let (name, proof, plan) ← match row with
      | ["send", name, proof] => pure (name, proof, none)
      | "align" :: name :: proof :: steps => do
        let [l, r, x, y] := steps.splitOn "/" | throw "expected four routes"
        pure (name, proof, some (Plan.mk l r x y))
      | _ => throw "expected send AXIOM PROOF or align with four routes"
    unless a.any (·.name == name) do throw s!"undeclared axiom {name}"
    FiniteTheory.insert (← references a rs) name (proof, plan)

def certifyOne (a : Axioms σ) (b : Stage τ) (i : Translation.MapOf σ τ)
    (refs : Entries Selection) (k : Key a) :
    Except String (Proof (theory b.axioms) (image i (theory a k))) := do
  let law := a.get k
  let (name, p) ← fetch refs law.name
  let d ← fetch b.proofs name
  let u := Interpretation.translate i law.lhs
  let w := Interpretation.translate i law.rhs
  match p with
  | none => d.asProof u w
  | some plan => d.align u w plan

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

def propose (a : Axioms σ) (b : Stage τ) (i : Translation.MapOf σ τ)
    (fuel : Nat) (row : Row) : Except String Row := do
  let ["derive", name, proof] := row | return row
  let some law := a.find? (·.name == name) | throw s!"undeclared axiom {name}"
  let d ← fetch b.proofs proof
  let plan ← d.suggest (Interpretation.translate i law.lhs)
    (Interpretation.translate i law.rhs) fuel
  return "align" :: name :: proof :: plan.tokens

/-- Expand only image requests. Check the two proof maps before printing
any rows. A later replay still checks the selected goal and model. -/
def expand (maps script : List Row) (fuel : Nat) : Except String (List Row) := do
  let j ← Translation.read maps
  let c ← read j script
  let f ← c.first.mapM (propose c.source.axioms c.middle j.first fuel)
  let g ← c.second.mapM (propose c.middle.axioms c.target j.second fuel)
  let _ ← certifyAll c.source.axioms c.middle j.first f
  let _ ← certifyAll c.middle.axioms c.target j.second g
  return script.takeWhile (· != ["first"]) ++ [["first"]] ++ f ++ [["second"]] ++ g

end SquareKit.FiniteTheory.Script

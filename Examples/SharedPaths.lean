import Examples.ScriptReplay

/-! Select a composable pair of named interpretations or assemble raw row fragments.
Both feed the same term, model and proof checkers. Only selected paths are certified. -/

namespace SquareKit.FiniteTheory.Shared
open FirstOrderCompiler

abbrev Rows := List Row

inductive Section where
  | part (body : Rows)
  | theory (syntaxRows proofs : Rows)
  | arrow (src dst : String) (images proofs : Rows)
  | model (dst size : String) (values : Rows)
  | via (f g : String)
  | assemble (source middle first target second : String)
      (sourceProof middleProof targetProof firstProof secondProof : String)

abbrev Book := Entries Section

def sectionOf (head : Row) (body : Rows) : Except String (String × Section) := do
  match head with
  | ["part",key] => return (key,.part body)
  | ["theory",key] =>
    let [s,p] := body.splitOn ["proofs"] | throw s!"expected proofs in {key}"
    return (key,.theory s p)
  | ["arrow",key,src,dst] =>
    let [s,p] := body.splitOn ["proofs"] | throw s!"expected proofs in {key}"
    return (key,.arrow src dst s p)
  | ["model",key,dst,n] => return (key,.model dst n body)
  | ["via",key,f,g] =>
    unless body.isEmpty do throw "unexpected rows after via"
    return (key,.via f g)
  | ["assemble",key] =>
    let [["maps",s,m,f,t,g],["laws",p,q,r,u,v]] := body | throw "expected maps and laws"
    return (key,.assemble s m f t g p q r u v)
  | _ => throw s!"unknown declaration {head}"

def read (rs : Rows) : Except String Book := do
  let parts := rs.splitOn ["end"]
  unless parts.getLast? = some [] do throw "expected end"
  let sections := parts.dropLast
  sections.foldlM (fun book rows => do
    let h :: rest := rows | throw "empty declaration"
    let (name,s) ← sectionOf h rest
    insert book name s) []

structure Linkage where
  names : List String
  syntaxRows : Rows
  proofRows : Rows

def join (s m f t g p q r u v : Rows) (names : List String) : Linkage :=
  ⟨names,s ++ [["middle"]] ++ m ++ f ++ [["target"]] ++ t ++ g,
    p ++ [["middle"]] ++ q ++ [["target"]] ++ r ++ [["first"]] ++ u ++ [["second"]] ++ v⟩

namespace Book
variable (d : Book)

def fragment (key : String) : Except String Rows := do
  let .part body ← fetch d key | throw s!"expected part {key}"
  return body

def stage (key : String) : Except String (Rows × Rows) := do
  let .theory s p ← fetch d key | throw s!"expected theory {key}"
  return (s,p)

def assemble (key modelTarget : String) : Except String Linkage := do
  match ← fetch d key with
  | .via first second =>
    let .arrow a b f u ← fetch d first | throw s!"expected arrow {first}"
    let .arrow c z g v ← fetch d second | throw s!"expected arrow {second}"
    unless b = c do throw s!"cannot follow {b} by {c}"
    unless z = modelTarget do throw s!"expected model of {z}"
    let (s,p) ← d.stage a
    let (m,q) ← d.stage b
    let (t,r) ← d.stage z
    for body in [m,t] do
      unless body.all (·.head? == some "op") do throw "expected only operations in destination"
    for body in [f,g] do
      if body.any (·.head? == some "op") then throw "operation in arrow"
    return join s m f t g p q r u v [a,b,first,z,second]
  | .assemble s m f t g p q r u v =>
    unless t = modelTarget do throw s!"expected model of {t}"
    return join (← d.fragment s) (← d.fragment m) (← d.fragment f) (← d.fragment t)
      (← d.fragment g) (← d.fragment p) (← d.fragment q) (← d.fragment r)
      (← d.fragment u) (← d.fragment v) [s,m,f,t,g,p,q,r,u,v]
  | _ => throw s!"expected path {key}"

end Book

structure Query where
  path : String
  program : String
  law : String
  model : String

structure Run where
  declaration : Linkage
  proof : Script.Request

def Book.resolve (d : Book) (q : Query) : Except String Run := do
  let .model z n body ← fetch d q.model | throw s!"expected model {q.model}"
  let a ← d.assemble q.path z
  let j ← Translation.readSingle (a.syntaxRows ++ [["size",n],["model",q.model]] ++ body)
  unless q.program = j.name do throw s!"unknown program {q.program}"
  let c ← Script.read j a.proofRows
  let law ← fetch c.source.proofs q.law
  return ⟨a,j,c,law,← fetch j.models q.model⟩

structure Report where
  names : List String
  program : String
  first : Rows
  second : Rows
  transfer : Script.Summary
  size : Nat
  outputs : List (List Nat)
  deriving DecidableEq, Repr

namespace Run
variable (r : Run)

def translated := r.proof.job.translated

def expected (x v : Value r.proof.job.n) :=
  (eval (meaning r.proof.model) r.translated (((),x),v)).val

def grid := List.ofFn fun x => List.ofFn (r.expected x)

def describe (t : r.proof.Transfer) : Report :=
  ⟨r.declaration.names,Translation.display r.translated,r.proof.chain.first,
    r.proof.chain.second,t.describe,r.proof.job.n+1,r.grid⟩

def report : Except String Report := do
  let t ← r.proof.transfer
  unless r.proof.test do throw "selected model fails a target law"
  return r.describe t

structure Guarantee (a : Report) : Prop where
  checked : r.report = .ok a
  declarations : a.names = r.declaration.names
  term : a.program = Translation.display r.translated
  first : a.first = r.proof.chain.first
  second : a.second = r.proof.chain.second
  size : a.size = r.proof.job.n+1
  model : r.proof.Satisfies r.proof.model
  transfer : r.proof.Guarantee (.proved a.transfer)
  execution : ∀ x v : Value r.proof.job.n, a.outputs[x.val]?.bind (·[v.val]?) =
    some (run r.proof.model r.translated x v).val

theorem grid_eq (x v : Value r.proof.job.n) :
    r.grid[x.val]?.bind (·[v.val]?) = some (run r.proof.model r.translated x v).val := by
  rw [grid,List.getElem?_ofFn,dite_eq_left x.isLt]
  change (List.ofFn (r.expected x))[v.val]? = _
  rw [List.getElem?_ofFn,dite_eq_left v.isLt,run_eq]
  rfl

theorem sound (a : Report) (e : r.report = .ok a) : r.Guarantee a := by
  have checked := e
  unfold report at e
  cases ht : r.proof.transfer with
  | error msg => rw [ht] at e; contradiction
  | ok t =>
    rw [ht] at e
    have sat : r.proof.test = true := by
      cases k : r.proof.test with
      | true => rfl
      | false => rw [k] at e; contradiction
    rw [sat] at e
    change Except.ok (r.describe t) = Except.ok a at e
    cases e
    have h := r.proof.test_iff.mp sat
    have s := r.proof.sound h (.proved t.describe) (by simp [Script.Request.accepts,ht])
    exact ⟨checked,rfl,rfl,rfl,rfl,rfl,h,s,r.grid_eq⟩

end Run
end SquareKit.FiniteTheory.Shared

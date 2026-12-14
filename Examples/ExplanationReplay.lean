import Examples.DisputedPair
import Examples.ScriptReplay

/-! Bind a checked finding to two interpretation files and one relation request. -/
namespace SquareKit.FiniteTheory.Translation.Completion
open FirstOrderCompiler

private def parsePair (n m : Nat) (x y : String) : Except String (Cell n m) := do
  let some z := cell? n m (← number x,← number y) | throw s!"pair outside carriers {x}:{y}"
  return z

def parsePairs (n m : Nat) (args : Row) : Except String (Finset (Cell n m)) := do
  let ps ← args.mapM fun a => do
    let [x,y] := NamedChoices.parts a | throw "expected X:Y"
    parsePair n m x y
  return ps.toFinset

def resolve (xs ys request : List Row) : Except String Dispute := do
  let [["models",p,q],["kind",k],"seeds" :: seed,"allow" :: allowed,["pair",x,y]] := request
    | throw "expected models, kind, seeds, allow and pair"
  let kind ← match k with
    | "arbitrary" => pure Presentation.arbitrary
    | "labels" => pure Presentation.byLabels
    | _ => throw "expected arbitrary or labels"
  let a ← Translation.read xs
  let b ← Translation.read ys
  if h : b.source = a.source then
    let l : Destination a.source a.n := ⟨a.target,Interpretation.compose a.first a.second,← fetch a.models p⟩
    let r : Destination b.source b.n := ⟨b.target,Interpretation.compose b.first b.second,← fetch b.models q⟩
    let upper ← if allowed == ["all"] then pure Finset.univ else parsePairs a.n b.n allowed
    return ⟨a.source,a.n,b.n,l,h ▸ r,kind,← parsePairs a.n b.n seed,upper,← parsePair a.n b.n x y⟩
  throw "different source vocabularies"

def replay (xs ys request : List Row) (f : Finding) : Bool :=
  match resolve xs ys request with
  | .error _ => false
  | .ok d => d.verify f

def Verified (left right request : String) (f : Finding) : Prop :=
  ∃ d, resolve (rows left) (rows right) (rows request) = .ok d ∧ d.Meaning f

theorem verify {left right request : String} {xs ys rs : List Row} {f : Finding}
    (a : rows left = xs) (b : rows right = ys) (c : rows request = rs)
    (h : replay xs ys rs f = true) : Verified left right request f := by
  rw [Verified,a,b,c]
  unfold replay at h
  cases e : resolve xs ys rs with
  | error _ => rw [e] at h; contradiction
  | ok d => exact ⟨d,rfl,d.verified f (by rwa [e] at h)⟩

end SquareKit.FiniteTheory.Translation.Completion

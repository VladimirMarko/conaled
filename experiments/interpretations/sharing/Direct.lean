import Examples.SharedPaths

/-! Direct control. The literals below are the source of this example.
No top-level path language, external input witness or second model. -/
namespace SquareKit.FiniteTheory.Shared.Direct

def S : Rows := [
  ["op", "step", "1"],
  ["op", "pin", "1"],
  ["op", "start", "0"],
  ["program", "move"],
  ["return", "step:x"]]

def M : Rows := [
  ["op", "spin", "1"],
  ["op", "back", "1"],
  ["op", "reset", "1"],
  ["op", "rest", "1"],
  ["op", "seed", "0"]]

def sProof : Rows := [
  ["law", "undo"],
  ["let", "w", "start"],
  ["let", "z", "step:x"],
  ["return", "step:z"],
  ["return", "x"],
  ["law", "point"],
  ["let", "z", "start"],
  ["return", "pin:z"],
  ["return", "start"],
  ["instantiate", "exchanged", "undo"],
  ["return", "v"],
  ["return", "x"],
  ["instantiate", "twice", "undo"],
  ["let", "x", "start"],
  ["return", "pin:x"],
  ["return", "v"],
  ["chain", "goal", "twice", "point"]]

def mProof : Rows := [
  ["law", "spinBack"],
  ["let", "w", "seed"],
  ["let", "z", "spin:x"],
  ["return", "spin:z"],
  ["return", "x"],
  ["law", "twiceBack"],
  ["let", "w", "seed"],
  ["let", "z", "back:x"],
  ["return", "back:z"],
  ["return", "x"],
  ["law", "resting"],
  ["let", "z", "seed"],
  ["return", "rest:z"],
  ["return", "seed"]]

def F : Rows := [
  ["image", "step", "a"],
  ["return", "spin:a"],
  ["image", "pin", "a"],
  ["return", "rest:a"],
  ["image", "start"],
  ["return", "seed"]]

def fProof : Rows := [
  ["send", "undo", "spinBack"],
  ["send", "point", "resting"]]

def B : Rows := [
  ["image", "step", "a"],
  ["return", "back:a"],
  ["image", "pin", "a"],
  ["return", "rest:a"],
  ["image", "start"],
  ["return", "seed"]]

def bProof : Rows := [
  ["send", "undo", "twiceBack"],
  ["send", "point", "resting"]]

def T : Rows := [
  ["op", "flip", "1"],
  ["op", "fixed", "1"],
  ["op", "clear", "1"],
  ["op", "stop", "1"],
  ["op", "zero", "0"]]

def G : Rows := [
  ["image", "spin", "a"],
  ["return", "flip:a"],
  ["image", "back", "a"],
  ["return", "fixed:a"],
  ["image", "reset", "a"],
  ["return", "clear:a"],
  ["image", "rest", "a"],
  ["return", "stop:a"],
  ["image", "seed"],
  ["return", "zero"]]

def tProof : Rows := [
  ["law", "flipBack"],
  ["return", "x"],
  ["let", "w", "zero"],
  ["let", "z", "flip:x"],
  ["return", "flip:z"],
  ["law", "alternate"],
  ["let", "w", "zero"],
  ["let", "z", "flip:x"],
  ["return", "flip:z"],
  ["return", "x"],
  ["law", "fixedBack"],
  ["let", "w", "zero"],
  ["let", "z", "fixed:x"],
  ["return", "fixed:z"],
  ["return", "x"],
  ["law", "stopped"],
  ["let", "z", "zero"],
  ["return", "stop:z"],
  ["return", "zero"],
  ["reverse", "flipped", "flipBack"]]

def gProof : Rows := [
  ["send", "spinBack", "flipped"],
  ["send", "twiceBack", "fixedBack"],
  ["send", "resting", "stopped"]]

def tables : Rows := [
  ["size", "3"],
  ["model", "test"],
  ["flip", "0", "2", "1"],
  ["fixed", "0", "1", "2"],
  ["clear", "0", "0", "0"],
  ["stop", "0", "2", "1"],
  ["zero", "0"]]

def request (image proof : Rows) : Except String Run := do
  let a := join S M image T G sProof mProof tProof proof gProof []
  let j ← Translation.readSingle (a.syntaxRows ++ tables)
  let c ← Script.read j a.proofRows
  return ⟨a,j,c,← fetch c.source.proofs "goal",← fetch j.models "test"⟩

def checks (image proof : Rows) (leaf : String) (grid : List (List Nat)) : Bool :=
  match request image proof with
  | .error _ => false
  | .ok r =>
    match r.report with
    | .error _ => false
    | .ok a => decide (a.transfer.target = [leaf,"stopped"] ∧ a.outputs = grid)

theorem verified {image proof : Rows} {leaf : String} {grid : List (List Nat)}
    (h : checks image proof leaf grid = true) :
    ∃ r a, request image proof = .ok r ∧ r.Guarantee a ∧
      a.transfer.target = [leaf,"stopped"] ∧ a.outputs = grid := by
  unfold checks at h
  split at h
  · contradiction
  · rename_i r e
    split at h
    · contradiction
    · rename_i a k
      exact ⟨r,a,e,r.sound a k,of_decide_eq_true h⟩

theorem forward :
    checks F fProof "flipBack" [[0,0,0],[2,2,2],[1,1,1]] = true := by decide +kernel

theorem backward :
    checks B bProof "fixedBack" [[0,0,0],[1,1,1],[2,2,2]] = true := by decide +kernel

end SquareKit.FiniteTheory.Shared.Direct

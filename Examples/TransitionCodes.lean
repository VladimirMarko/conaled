import Applications.Incremental.Ordered.Dictionary
import Examples.OrderedRecognition

/-! Closed products, an uncovered edit, and a change of observation. -/
namespace Examples.TransitionCodes
open LanguageDerivatives Incremental.Ordered Examples.OrderedRecognition Letter

scoped instance letterFintype : Fintype Letter where
  elems := {keep,reset,advance}
  complete x := by cases x <;> simp

def shift {r : Nat} (i : Fin r) : Fin (r+r) := i.castAdd r
def constant {r : Nat} (i : Fin r) : Fin (r+r) := Fin.natAdd r i

def word {r : Nat} (i : Fin (r+r)) : List Letter :=
  Fin.addCases (fun j => List.replicate j.val advance)
    (fun j => reset :: List.replicate j.val advance) i

def compose {r : Nat} (i j : Fin (r+r)) : Fin (r+r) :=
  Fin.addCases (fun b =>
    Fin.addCases (fun a => shift (a+b)) (fun a => constant (a+b)) i)
    constant j

/-- Rotations first, followed by constants. -/
def recipe (k : Nat) : Recipe Letter ((k+2)+(k+2)) where
  unit := shift 0
  code
    | keep => shift 0
    | advance => shift 1
    | reset => constant 0
  product := Vector.ofFn fun i => Vector.ofFn (compose i)
  words := Vector.ofFn word

def padded (a b : Nat) : Machine Letter (Fin ((a+2)+b)) where
  next s l := Fin.addCases (fun i => ((counter (a+1)).next i l).castAdd b)
    (Fin.natAdd (a+2)) s
  nullable s := s == 0

def reverseRecipe (k : Nat) : Recipe Letter ((k+2)+(k+2)) :=
  { recipe k with product := Vector.ofFn fun i => Vector.ofFn fun j => compose j i }

def missingReset : Recipe Letter 2 where
  unit := 0
  code a := if a == advance then 1 else 0
  product := Vector.ofFn fun i => Vector.ofFn fun j => i+j
  words := #v[[],[advance]]

private theorem checked : (check toggle (build toggle (recipe 0))).isSome := by decide +kernel
private theorem reversed : (check toggle (build toggle (reverseRecipe 0))).isSome = false := by decide +kernel
private theorem incomplete : (check toggle (build toggle missingReset)).isSome = false := by decide +kernel

def small := (check toggle (build toggle (recipe 0))).get checked

private theorem any_start (s : Fin 2) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe (encode small) (accept toggle s ∘ decode small)
    op.observe (op.replay (op.init w) ps) = toggle.run s (ps.foldl (substitutions Letter).update w) :=
  code_recognition small s w ps

private theorem hidden :
    let op := observe (encode small) (accept toggle 0 ∘ decode small)
    let t := op.init [keep,keep]
    (show Bool from op.observe t) = false ∧ (show Bool from op.observe (op.replay t [(1,reset)])) = false ∧
    (show Bool from op.observe (op.replay t edits)) = false ∧
    (show Bool from op.observe (op.replay t [(0,advance)])) = true := by decide +kernel

/-- Cycle the pairs, toggle at pair zero, or keep the state. -/
def lamps (r : Nat) [NeZero r] : Machine Letter (Fin (r*2)) where
  nullable s := s == 0
  next s a := match a with
    | keep => s
    | reset => finProdFinEquiv (s.divNat - 1,s.modNat)
    | advance => if s.divNat = 0 then finProdFinEquiv (0,s.modNat+1) else s

def lampWord {r : Nat} (i : Fin (r * 2^r)) :=
  ((List.range r).flatMap fun j =>
    if i.modNat.val.testBit j then [advance,reset] else [reset]) ++
    List.replicate i.divNat.val reset

def lampsRecipe (r : Nat) [NeZero r] : Recipe Letter (r * 2^r) where
  unit := 0
  code
    | keep => 0
    | advance => 1
    | reset => finProdFinEquiv (1,0)
  product := Vector.ofFn fun i => Vector.ofFn fun j =>
    let other := ((BitVec.ofFin j.modNat).rotateLeft i.divNat.val).toFin
    finProdFinEquiv (i.divNat+j.divNat, i.modNat.xor other)
  words := Vector.ofFn lampWord

def routes : Vector (List Letter) 8 :=
  Vector.ofFn fun i => (if i.val % 2 = 1 then [advance] else []) ++
    List.replicate ((4 - i.val/2)%4) reset

private theorem all_lamps :
    ∀ t : Fin 8, (transition (lamps 4) routes[t.val]).get 0 = t := by decide +kernel

variable {k : Nat}

private theorem at_least_four (v : Dictionary toggle k) : 4 ≤ k :=
  generated_le (d := small) (p := recipe 0) (Option.some_get checked).symm v

private theorem covered (u : Table 2) :
    (∃ i, small.read i = u) ↔ ∃ w, transition toggle w = u :=
  generated small (p := recipe 0) (Option.some_get checked).symm u

private theorem reaches (d : Dictionary (lamps 4) k) : 8 ≤ k :=
  states_le_codes d 0 fun t => ⟨routes[t.val],all_lamps t⟩

def noAccept : Machine Letter (Fin 2) := {toggle with nullable := fun _ => false}

private theorem same_actions (w : List Letter) (ps : List (Nat × Letter)) :
    let d := small.retarget noAccept rfl
    let op := observe (encode d) (accept noAccept 1 ∘ decode d)
    op.observe (op.replay (op.init w) ps) = noAccept.run 1 (ps.foldl (substitutions Letter).update w) :=
  code_recognition (small.retarget noAccept rfl) 1 w ps

private theorem omitted_letter_only :
    let p := build toggle missingReset
    (∀ i j, p.read i = p.read j → i = j) ∧
    p.read p.unit = 1 ∧
    (∀ i j, p.read (p.combine i j) = p.read i * p.read j) ∧
    (∀ a, p.read (p.code a) = letter toggle a ↔ a ≠ reset) := by
  decide +kernel

private theorem orientation :
    let p := build toggle (recipe 0)
    let r := p.code reset
    let a := p.code advance
    p.combine r a ≠ p.combine a r ∧
    accept toggle 0 (p.read (p.combine r a)) ≠ accept toggle 0 (p.read (p.combine a r)) := by
  decide +kernel

end Examples.TransitionCodes

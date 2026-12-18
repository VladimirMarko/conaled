import Applications.Memoization.Selection
import Examples.FiniteSharing

/-! One policy for pivot residuals and stencil output, with effect boundaries. -/
namespace Examples.SharingPolicy
open Applications.Memoization Applications.Memoization.Batch Applications.Matroid
open FiniteSharing (table)
variable {n : Nat}

private theorem bounded_batch (xs : List (Fin n)) {cap : Nat} (h : xs.length ≤ cap)
    (fee budget : Nat) :
    let m := select n fee budget (ceiling cap)
    slots n (predict [] xs) m ≤ budget ∧
      price n fee (predict [] xs) m ≤ price n fee (ceiling cap) m := by
  intro m
  have b := capped xs h m fee
  exact ⟨b.1.trans (cheapest n fee budget (ceiling cap)).1,b.2⟩

private def tick (_ : Fin 2) (s : Nat) : Except Unit (Nat × Nat) := .ok (s,s+1)

private theorem changes_state : ¬ Nonempty (Permission tick) := by
  rintro ⟨p⟩
  have e := p.pure_read 0 0
  simp [tick] at e

private theorem repeated (s : Nat) :
    compile (table 2) tick (.refuted changes_state) 50 2 s [0,0] =
      (.incompatible,.ok ([s,s+1],s+2)) ∧
    reads tick s [0,0] ≠ .ok ([s,s],s+1) := by
  refine ⟨rfl,?_⟩
  change Except.ok ([s,s+1],s+2) ≠ (Except.ok ([s,s],s+1) : Except Unit _)
  simp

private def partialRow (i : Fin 2) (s : Nat) : Except Unit (Nat × Nat) :=
  if i = 0 then .ok (7,s) else .error ()

private theorem can_fail : ¬ Nonempty (Permission partialRow) := by
  rintro ⟨p⟩
  have e := p.pure_read 1 0
  simp [partialRow] at e

private theorem speculation (s : Nat) :
    compile (table 2) partialRow (.refuted can_fail) 50 2 s [0] =
      (.incompatible,.ok ([7],s)) ∧
    reads partialRow s (List.finRange 2) = .error () := ⟨rfl,rfl⟩

private def pureRow (f : Fin n → Nat) (i : Fin n) (s : Nat) :
    Except Unit (Nat × Nat) := .ok (f i,s)

private def permit (f : Fin n → Nat) : Permission (pureRow f) := ⟨f,fun _ _ => rfl⟩

private theorem no_evidence (f : Fin n → Nat) (s : Nat) (xs : List (Fin n)) :
    (compile (table n) (pureRow f) .missing 50 n s xs).1 = .missingProof ∧
    (compile (table n) (pureRow f) .missing 50 n s xs).2 =
      (compile (table n) (pureRow f) (.certified (permit f)) 50 n s xs).2 :=
  ⟨rfl,(compile_eq _ _ _ _ _ _ _).trans (compile_eq _ _ _ _ _ _ _).symm⟩

private def stencil (seed : Nat) :=
  Stencil.composed (· + ·) (fun i : Fin 8 => i + 1) (fun i => seed + i.val) 4

private def pivot :=
  PivotScan.extend (· * ·) .composed id (fun i : Fin 8 => i.val + 1) 0
    (fun i => 2*i.val + 1)

private theorem fresh_input :
    let xs : List (Fin 8) := [0,1,0]
    (sparse (stencil 3) [] xs).1 ≠ (sparse (stencil 4) [] xs).1 := by
  decide +kernel

private def trial (name : String) (f : Fin 8 → Nat) (fee budget : Nat)
    (xs : List (Fin 8)) (cap : Option Nat := none) : Except String String := do
  let w := predict [] xs
  let quoted := cap.elim w ceiling
  let setup := if cap.isSome then 3 else preparation w
  let m := select 8 fee budget quoted
  let methods := [Method.direct,.table,.memo]
  let costs := methods.map (price 8 fee w)
  let used := slots 8 w m
  let pay := price 8 fee w m
  let expected := xs.map f
  let memo := sparse f [] xs
  unless memo.2 == w && used ≤ budget && cap.all (xs.length ≤ ·) &&
      methods.all (fun p => execute (table 8) f xs p == expected) &&
      methods.all (fun p => slots 8 quoted p > budget ||
        price 8 fee quoted m ≤ price 8 fee quoted p) do
    throw name
  match compile (table 8) (pureRow f) (.certified (permit f)) fee budget 73 xs with
  | (.chosen actual,.ok (ys,s)) =>
    unless ys == expected && s == 73 && actual == select 8 fee budget w do throw name
  | _ => throw name
  return s!"{name} {[w.requests,w.misses,w.probes]} {costs} {repr m} {[setup,used,pay+setup]} {expected.sum}"

def report : Except String (List String) := do
  let allRows := List.finRange 8
  let twice := allRows ++ allRows
  let sparseKeys := List.flatten (List.replicate 6 [0,7])
  return [
    ← trial "pivot" pivot 7 8 twice,
    ← trial "single" (stencil 3) 31 8 [7],
    ← trial "repeat" (stencil 3) 31 2 (List.replicate 12 5),
    ← trial "sparse" (stencil 3) 31 4 sparseKeys,
    ← trial "changed" (stencil 4) 31 4 sparseKeys,
    ← trial "no-room" (stencil 3) 31 3 sparseKeys,
    ← trial "dense" (stencil 3) 31 8 allRows,
    ← trial "twice" (stencil 3) 31 8 twice,
    ← trial "cap-full" (stencil 3) 31 8 twice (some 16),
    ← trial "cap-short" (stencil 3) 31 8 [7] (some 16),
    ← trial "empty" (stencil 3) 31 0 []]

end Examples.SharingPolicy

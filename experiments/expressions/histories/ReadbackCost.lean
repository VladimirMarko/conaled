import Readback
import Controls

namespace HistoryReadback
open Histories Branches SquareKit.Author AuthorText

def nodes : P n → Nat
  | .alt p q | .branch _ p q | .seq p q => 1 + nodes p + nodes q
  | _ => 1

def many : (d : Nat) → {n : Nat} → P n
  | 0, _ => .pure false
  | d+1, _ => .seq (.alt (.pure false) (.pure true)) (many d)

theorem shared_nodes (d : Nat) : nodes (many d : P n) = 4*d + 1 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [many,nodes,ih]; omega

theorem duplicate (ys : Runs) :
    joinRuns [([],false),([],true)] (fun _ => ys) = ys ++ ys := by
  simp [joinRuns]

theorem runs_many (d : Nat) (v : Fin n → Bool) :
    run full (many d) v = List.replicate (2^d) ([],false) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [many,run,ih,List.cons_append,List.nil_append]
    rw [duplicate, pow_succ, Nat.mul_two, List.replicate_add]

theorem nodes_replicate (n : Nat) :
    nodes (listCode (List.replicate n ([],false))) = 2*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,listCode,nodes,path,ih]
    change 1 + 1 + (2*n + 1) = _
    omega

theorem expanded_nodes (d : Nat) : nodes (normalize (many d)) = 2 * 2^d + 1 := by
  rw [normalize,runs_many,nodes_replicate]

example : quoteRuns exampleTerm =
    .alt (path [false,true] false) (.alt (path [true] false) .fail) := by
  rw [quoteRuns,demo_full]
  rfl

example : compare exampleTerm (user_val Answer red) = false := by decide +kernel
example : compare forgetPrefix (user_val Answer red) = true ∧
    forgetPrefix ≠ user_val Answer red := ⟨by decide +kernel, different_prefix⟩

example : encode (quoteRuns forgetPrefix) Fin.elim0 ≠ forgetPrefix :=
  fun h => reset_excluded ((fixed_iff _).mp h)

def pair (a b : Bool) : Experiment := encode (.alt (.pure a) (.pure b)) Fin.elim0

example : compare (pair false true) (pair true false) = false := by decide +kernel
example : compare (pair false false) (user_val Answer false) = false := by decide +kernel

#eval [0,1,2,5,10].map fun d =>
  let p : P 0 := many d
  (d, nodes p, (run full p Fin.elim0).length, nodes (normalize p))

end HistoryReadback

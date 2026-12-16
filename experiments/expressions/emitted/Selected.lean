import Traces

namespace StreamBlocks
open StackMachine FirstOrderCompiler CounterZip

set_option autoImplicit false
set_option warningAsError true

def used (k : Image) (s : Small) :=
  (trace k.tick (((),pack s),())).2

def branchCode (x : E) := listing name (retain x []) ++ ["IF"]
def leafCode (x : Term Op [pos] out) := listing name (compileCode x [])

theorem choose (u v : Body) (s : Small) (g : E) :
    (trace ((Block.branch g u v).emit []) (((), pack s),())).2 =
      branchCode g ++
        (trace ((if test (eval denote g ((),pack s)) then u else v).emit [])
          (((),pack s),())).2 := by
  simp only [Block.emit, trace, branchCode, List.append_assoc, List.cons_append,
    List.nil_append]
  simp only [run_retain denote g ((),pack s) (s := []) ()]
  split_ifs <;> rfl

theorem active_path (p q : Nat) (s : Small) :
    used (generate p q none) s =
      branchCode flag ++ (trace ((if s.held.isSome then right q else left p).emit [])
        (((),pack s),())).2 := by
  unfold used generate body
  rw [choose]
  rcases s with ⟨_,_,_|x⟩ <;> rfl

theorem same_left (p : Nat) :
    branchCode (.prim .rem (.pair i (num p))) =
      branchCode (.prim .rem (.pair i (num 0))) := rfl

theorem same_right (p : Nat) :
    branchCode (.prim .rem (.pair j (num p))) =
      branchCode (.prim .rem (.pair j (num 0))) := rfl

theorem one_call (p q : Nat) (s : Small) :
    (used (generate p q none) s).count "REM" = 1 ∧
    (used (generate p q none) s).count "INC" = 1 := by
  rw [active_path]
  rcases s with ⟨a,b,_|x⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, left]
    rw [choose, same_left p]
    split_ifs <;> simp only [silent, send, Block.emit, trace] <;> decide
  · simp only [Option.isSome_some, ↓reduceIte, right]
    rw [choose, same_right q]
    split_ifs <;> simp only [silent, send, Block.emit, trace] <;> decide

end StreamBlocks

import Budgets

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks
open StackMachine FirstOrderCompiler

def name : {a b : Ty} → Op a b → String
  | _, _, .lit _ => "LIT"
  | _, _, .inc => "INC"
  | _, _, .add => "ADD"
  | _, _, .rem => "REM"
  | _, _, .lt => "LT"

variable {a b : Ty} {s t : List Ty}

def trace {a b : Ty} {s t : List Ty} : Flow Op a s b t → Val Nat a × Stack Nat s →
    (Val Nat b × Stack Nat t) × List String
  | .block p, x => (run denote p x, listing name p)
  | .note m, x => (x,[s!"NOTE {m}"])
  | .seq p q, x =>
    let v := trace p x
    let w := trace q v.1
    (w.1, v.2 ++ w.2)
  | .branch p q, ((x,g),z) =>
    let v := if test g then trace p (x,z) else trace q (x,z)
    (v.1, "IF" :: v.2)

theorem size (p : Program Op a s b t) :
    (listing name p).length = p.instructions := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [listing, List.length_cons, ih, Program.instructions]; omega

theorem erases (p : Flow Op a s b t) (x) :
    (trace p x).1 = (p.execute denote test x).1 ∧
    (trace p x).2.length = (p.execute denote test x).2.cost := by
  induction p with
  | block p => exact ⟨rfl, size p⟩
  | note => exact ⟨rfl,rfl⟩
  | seq p q ih jh =>
    simp only [trace, Flow.execute, Flow.Log.thenDo, List.length_append, (ih _).1, (ih _).2,
      (jh _).1, (jh _).2, and_self]
  | branch p q ih jh =>
    rcases x with ⟨⟨v,g⟩,z⟩
    simp only [trace, Flow.execute, Flow.Log.turn, List.length_cons]
    split
    · exact ⟨(ih _).1, by rw [(ih _).2, Nat.add_comm]⟩
    · exact ⟨(jh _).1, by rw [(jh _).2, Nat.add_comm]⟩

end StreamBlocks

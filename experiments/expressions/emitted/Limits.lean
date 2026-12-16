import Accounting

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks
open Progress Progress.Sequence CounterZip

def actor (k : Image) :
    Feedback.Initialized Unit (Option State) (Option (FirstOrderCompiler.Val Nat pos)) where
  initial := some k.beginAt
  step := fun (_,s) => match sticky k.step s with
    | .inl (v,t) => (some v,t)
    | .inr t => (none,t)

theorem clocked (k : Image) :
    ∃! sb : Stream (Option (FirstOrderCompiler.Val Nat pos)) × Stream (Option State),
      Feedback.Solution (actor k) (fun _ => ()) sb.1 sb.2 :=
  Feedback.existsUnique_solution _ _

theorem no_same_tick : ¬ ∃ b : Bool, b = !b := by decide

def forked : Pipeline Port State :=
  Pipeline.combine (.leaf .left) (.leaf .left)

def twice := forked.fold machine (usePorts Trials.ticks Trials.ticks)

def shared : Step Nat State := fun x => .inl (some ((x,x+1),x+2))

theorem separate :
    (observe twice.step 2 twice.seed).view.1 = [(0,0)] ∧
    (observe shared 2 0).view.1 = [(0,1),(2,3)] := by decide

theorem shared_wrong : decode twice ≠ meaning shared 0 := by
  intro eq
  have h : SquareKit.PartialSpine.cons (0,0) .bottom ∈ meaning shared 0 := by
    rw [← eq]
    exact ⟨2, le_rfl⟩
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => cases h
  | succ n => rw [observe, shared] at h; cases h

/-- Counterexample to inferring work from a commuting square. Execute
the other arm as well, recording both traces. -/
def eager (p q : Nat) (s : Small) :=
  let a := trace ((left p).emit []) (((),pack s),())
  let b := trace ((right q).emit []) (((),pack s),())
  (unpack (if s.held.isSome then b.1.1 else a.1.1), a.2 ++ b.2)

theorem eager_eq (p q : Nat) (s : Small) :
    (eager p q s).1 = (generate p q none).step (pack s) := by
  rw [executable]
  simp only [eager, (erases _ _).1, direct, body, Block.eval]
  rw [Block.sound denote test (left p),Block.sound denote test (right q)]
  rcases s with ⟨_,_,_|x⟩ <;> rfl

theorem eager_extra (p q : Nat) (a b : Nat) (h : Option Nat) :
    (eager p q ⟨a,b,h⟩).2.count "REM" = 2 := by
  have first := (one_call p q ⟨a,b,none⟩).1
  have second := (one_call p q ⟨a,b,some 0⟩).1
  rw [active_path, List.count_append] at first second
  have zero : (branchCode flag).count "REM" = 0 := by decide
  rw [zero,Nat.zero_add] at first second
  simp only [eager,List.count_append]
  have sameL : (trace ((left p).emit []) (((),pack ⟨a,b,h⟩),())).2 =
      (trace ((left p).emit []) (((),pack ⟨a,b,none⟩),())).2 := by
    unfold left
    rw [choose,choose]
    simp only [i, FirstOrderCompiler.eval, FirstOrderCompiler.lookup, pack, num]
    split_ifs <;> simp only [silent, send, Block.emit, trace]
  have sameR : (trace ((right q).emit []) (((),pack ⟨a,b,h⟩),())).2 =
      (trace ((right q).emit []) (((),pack ⟨a,b,some 0⟩),())).2 := by
    unfold right
    rw [choose,choose]
    simp only [j, FirstOrderCompiler.eval, FirstOrderCompiler.lookup, pack, num]
    split_ifs <;> simp only [silent, send, Block.emit, trace]
  rw [sameL,sameR]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at first
  simp only [Option.isSome_some, ↓reduceIte] at second
  rw [first,second]

end StreamBlocks

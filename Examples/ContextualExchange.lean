import Examples.FinalPacketComparison
import Examples.ContextualPacket

/-! A free slot crosses two packet binders. The exchange swaps the
two free variables before reading the one that used to be newer. -/
namespace SquareKit.ContextualPacket
open FirstOrderCompiler LanguagePacket

namespace Exchange

def swap : Sub 2 2 := fun i => .var i.rev

abbrev Select := Index 4 → Body 4

def nested (choose : Select) : Body 2 :=
  .bind (.var 1) (.bind (.var 0) (choose (.succ (.var 2))))

def resolved (choose : Select) : Body 2 :=
  .bind (.var 0) (.bind (.var 0) (choose (.succ (.var 3))))

def captured : Body 2 := .bind (.var 0) (.bind (.var 0) (.last (.succ (.var 0))))
def shortened : Body 2 := .bind (.var 0) (.last (.succ (.var 2)))

theorem old : (nested .standard).subst swap = resolved .standard := rfl
theorem fresh : (nested .last).subst swap = resolved .last := rfl

theorem swapped (choose : Select) :
    ((nested choose).subst swap).lower.emit =
      Term.subst swap.lower (nested choose).lower.emit :=
  Body.quotation _ _

theorem twice (b : Body 2) :
    (b.subst (swap.comp swap)).lower.emit = b.lower.emit := by
  rw [Body.quotation, Sub.lower_comp]
  have h : @Eq (Term.Sub Op (scope 2) (scope 2)) (Term.Sub.comp swap.lower swap.lower)
      Term.Sub.ident := by
    funext _ v
    cases v with
    | here => rfl
    | there i => cases i with
      | here => rfl
      | there j => nomatch j
  rw [h, Term.subst_ident]

/-- Exact target syntax both preserves and reflects a proposed result. -/
theorem faithful {n m : Nat} (b : Body n) (s : Sub n m) (c : Body m) :
    Term.subst s.lower b.lower.emit = c.lower.emit ↔ b.subst s = c := by
  rw [← Body.quotation]
  constructor
  · exact fun h => Body.lower_injective _ _ (FinalPacket.emit_injective _ _ h)
  · intro h
    rw [h]

theorem swap_twice (b : Body 2) : (b.subst swap).subst swap = b := by
  rw [Body.subst_comp]
  apply (faithful b (swap.comp swap) b).mp
  rw [← Body.quotation]
  exact twice b

theorem target_rejects :
    let t := Term.subst swap.lower (nested .last).lower.emit
    t ≠ captured.lower.emit ∧ t ≠ (resolved .standard).lower.emit ∧ t ≠ shortened.lower.emit := by
  dsimp only
  rw [← swapped, fresh]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

def run (b : Body 2) (y z : Nat) :=
  (StackMachine.run denote ((compile (StackMachine.target Op denote) b.lower.emit).code [])
    ((((), y), z), ())).1

theorem no_lf_constant :
    ¬ ∃ zero : ∀ n, OpenPacket.Index (scope n), ∀ n ρ, eval denote (zero n) ρ = 0 := by
  rintro ⟨f, _⟩
  exact no_zero (f 0)

theorem stack (choose : Select) (y z : Nat) {tail} (r : StackMachine.Stack Nat tail) :
    StackMachine.run denote
      ((compile (StackMachine.target Op denote) ((nested choose).subst swap).lower.emit).code tail)
      ((((), y), z), r) =
    (fields ((nested choose).lower.meaning (((), z), y)), r) := by
  rw [swapped]
  exact (nested choose).execute swap (((), y), z) r

theorem run_eq (b : Body 2) (y z : Nat) :
    run b y z = fields (b.lower.meaning (((), y), z)) :=
  (congrArg Prod.fst (StackMachine.compile_correct denote b.lower.emit [] (((), y), z) ())).trans
    (b.lower.correct _)

theorem changed (y z : Nat) :
    run ((nested .standard).subst swap) y z = (y+2, y+2) ∧
    run ((nested .last).subst swap) y z = (y+2, y+3) ∧
    run captured y z = (z+2, z+3) ∧
    run shortened y z = run ((nested .last).subst swap) y z := by
  simp only [old, fresh, run_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Exchange

end SquareKit.ContextualPacket

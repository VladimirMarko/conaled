import Applications.Stack.Flow
import Applications.Stack.Retain
import Examples.PacketBranchControls

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine
open OpenPacket (Index Env)
variable {Γ : Ctx} {s : List Ty}

def dispatch (s : List Ty) : {G : Ctx} → Plan Source G →
    Flow Op (context G) s (.prod .base .base) s
  | _, .leaf a => .seq (.block (compileCode (payload a).1 s)) (.note a.requested)
  | _, .bind x p => .seq (.block (retain x s)) (dispatch s p)
  | _, .branch x p q => .seq (.block (retain x s)) (.branch (dispatch s p) (dispatch s q))

def nonzero (n : Nat) := decide (n ≠ 0)

def expense (s : List Ty) : {G : Ctx} → Plan Source G → Env G → Nat
  | _, .leaf a, _ => (compileCode (payload a).1 s).instructions + 1
  | _, .bind x p, ρ => (retain x s).instructions + expense s p (ρ,eval denote x ρ)
  | _, .branch x p q, ρ => (retain x s).instructions +
    (1 + if active x ρ then expense s p ρ else expense s q ρ)

theorem dispatch_correct (p : Plan Source Γ) (ρ : Env Γ) (z : Stack Nat s) :
    (p.dispatch s).execute denote nonzero (ρ,z) =
      (p.emit.machine s ρ z, ⟨p.route ρ,[p.ran ρ],p.expense s ρ⟩) := by
  induction p with
  | leaf a =>
    simp only [dispatch, Flow.execute, compileCode_correct, emit, map, machine,
      compile_correct, Flow.Log.thenDo, route, ran, expense]
    rfl
  | bind x p ih =>
    simp only [dispatch, Flow.execute, run_retain, ih, route, ran, expense,
      Flow.Log.thenDo, List.nil_append]
    simp only [emit, map, machine, compile_correct]
  | branch x p q ih jh =>
    simp only [dispatch, Flow.execute, run_retain, ih, jh, route, ran, expense,
      Flow.Log.thenDo, Flow.Log.turn, List.nil_append]
    simp only [emit, map, machine, compile_correct, nonzero, active, decide_eq_true_eq]
    split <;> rename_i h <;> simp [h]

end SquareKit.FinalPacket.Origin.Plan

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine
open OpenPacket (Index Env)
theorem marks_dispatch (p : Plan Source Γ) (s : List Ty) :
    (p.dispatch s).marks = p.positions := by
  induction p with
  | leaf => rfl
  | bind _ _ ih => exact ih
  | branch _ _ _ ih jh => simp only [dispatch, Flow.marks, List.nil_append, ih, jh, positions]

theorem source_result (p : Plan Source Γ) (ρ : Env Γ) {s} (z : Stack Nat s) :
    (p.dispatch s).execute denote nonzero (ρ,z) =
      ((fields (((p.select ρ).erase.run Late.journal) ρ).2,z),
        ⟨p.route ρ,[(p.select ρ).run reviewer],p.expense s ρ⟩) := by
  rw [dispatch_correct, (execute_selected p ρ z).1, (execute_selected p ρ z).2]

end SquareKit.FinalPacket.Origin.Plan

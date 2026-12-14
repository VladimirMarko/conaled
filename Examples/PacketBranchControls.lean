import Examples.PacketBounds
import Examples.NativeBitPolicy

/-! Observe capture and erasure under two binders, compare native
policy answers and test pruning before and after substitution. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Env Index Target)
open Late (One Three free outer inner)
open OpenPacket.Variant (bump)
open OpenPacket.Binder (doubleInput)
open FlagPacket (Policy)

/-- Interpret only the branch decisions of a native policy. The answer
controls a request mark, while both alternatives return the same packet. -/
def ofPolicy {Γ : Ctx} (x k : Index Γ) : Policy → Plan Source Γ
  | .keep => .leaf (.request k)
  | .zero => .leaf (implicitChoice k)
  | .ifSet y n => .branch x (ofPolicy x k y) (ofPolicy x k n)

theorem policy_run {Γ : Ctx} (x k : Index Γ) (p : Policy) (ρ : Env Γ) :
    (ofPolicy x k p).ran ρ = NativeBit.answer (active x ρ) p ∧
    ((ofPolicy x k p).select ρ).erase = .extra k := by
  unfold select
  induction p with
  | keep | zero => exact ⟨rfl,rfl⟩
  | ifSet _ _ ih jh =>
    simp only [ofPolicy,ran,pick,NativeBit.answer]
    split
    · exact ih
    · exact jh

def two (guard i : Index Three) (a b : Bool) : Plan Source One :=
  .bind (.prim .succ (.var .here)) (.bind (.prim .twice (.var .here))
    (.branch guard (.leaf (tagged a i)) (.leaf (tagged b i))))

def stage (p : Plan Source One) := (p.adjust bump).adjust doubleInput

theorem exact_source (i : Index Three) (n : Nat) :
    (stage (two free i true false)).select ((),n) = staged (nested .request i) := by
  rw [stage,select_adjust,select_adjust]
  rfl

example : observe ((stage (two free free true false)).select ((),3)) = ([8,16],(8,9),true) ∧
    observe ((stage (two free outer true false)).select ((),3)) = ([8,16],(9,10),true) ∧
    observe ((stage (two free inner true false)).select ((),3)) = ([8,16],(17,18),true) ∧
    observe ((((two free free true false).adjust doubleInput).adjust bump).select ((),3)) =
      ([9,18],(9,10),true) := ⟨rfl,rfl,rfl,rfl⟩

/-- At identical inputs change only the test. Both selected sources
erase to exactly the same scoped code, hence every old observation agrees. -/
theorem choice_only :
    let p := two free inner true false
    let q := two outer inner true false
    let ρ : Env One := ((),0)
    p.positions = q.positions ∧ p.route ρ = [false] ∧ q.route ρ = [true] ∧
    p.ran ρ = false ∧ q.ran ρ = true ∧ (p.select ρ).erase = (q.select ρ).erase :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : (two free inner true true).monitor = .fixed true := rfl

example (A : Algebra) :
    (pair true false).onDemand ((),0) A (fun h => Bool.false_ne_true h |>.elim) =
      A.extra (.var .here) := rfl

example : (pair true false).prune.positions = [true,false] ∧
    ((pair true false).adjust bump).prune.positions = [true] ∧
    ((pair true false).prune.adjust bump).positions = [true,false] ∧
    ((pair true false).adjust bump).route ((),3) = [true] ∧
    ((pair true false).adjust bump).prune.route ((),3) = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Splitting the same binder out of an old leaf changes the plan,
even though the selected old code and all its observations agree. -/
theorem split_boundary (x : Index Γ) (a : Source (.base :: Γ)) :
    let p := Plan.leaf (Source.bind x a)
    let q := Plan.bind x (.leaf a)
    (∀ ρ, p.select ρ = q.select ρ) ∧ p.positions = q.positions ∧ p.emit ≠ q.emit :=
  ⟨fun _ => rfl,rfl,fun h => by cases h⟩

example (a : Source Γ) (ρ : Env Γ) :
    (Plan.leaf a).select ρ = a ∧ (Plan.leaf a).positions = [a.requested] ∧
    (Plan.leaf a).ran ρ = a.requested := ⟨rfl,rfl,rfl⟩

example (s : Term.Sub Op One One) (ρ : Env One) {tail} (z : StackMachine.Stack Nat tail) :
    let p := two free inner true false
    ((p.adjust s).emit.prune).machine tail ρ z =
      (fields (((p.select (Term.Sub.pull denote s ρ)).erase.run Late.journal)
        (Term.Sub.pull denote s ρ)).2,z) := by
  intro p
  rw [prune_machine,execute_adjust,(execute_selected _ _ _).1]

example (ρ : Env One) : OneBit (.prim .succ (.var .here) : Index One) := by
  apply (oneBit_iff _ ρ).mpr
  exact fun _ => rfl

example (p : Plan Source One) (ρ : Env One) :
    (stage p).prune.monitor.read ρ =
      p.ran (Term.Sub.pull denote bump (Term.Sub.pull denote doubleInput ρ)) := by
  rw [monitor_correct,prune_run,stage,ran_adjust,ran_adjust]

example (a b : Bool) : (pair a b).positions = [a,b] := by
  simp only [pair,positions,mark_tagged,List.singleton_append]

example (a b : Bool) (p : Plan Source One) (e : p.emit = (pair false false).emit)
    (m : p.positions = [a,b]) : p = pair a b :=
  reconstruct (e.trans (one_skeleton a b).symm) (by simp only [m,pair,positions,mark_tagged]; rfl)

example (ρ : Env One) : ((pair true false).select ρ = (pair false false).select ρ) ↔
    (pair true false).ran ρ = false := by
  rw [picked_iff,one_skeleton true false, and_iff_right rfl]
  simp [pair,ran,tagged,implicitChoice,Source.old]

end SquareKit.FinalPacket.Origin.Plan

import Examples.PacketPositions

/-! Use the ordinary stack compiler inside host control flow.
Eliminate impossible alternatives under a syntactic successor test. -/
namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Index Env Target)
variable {Γ Δ : Ctx} {s : List Ty}

abbrev Job (Γ : Ctx) (s : List Ty) :=
  Env Γ → StackMachine.Stack Nat s → (Nat × Nat) × StackMachine.Stack Nat s

def machine (s : List Ty) : {G : Ctx} → Plan Target G → Job G s
  | _, .leaf a =>
    let c := (compile (StackMachine.target Op denote) a).code s
    fun ρ z => StackMachine.run denote c (ρ,z)
  | _, .bind x p =>
    let c := (compile (StackMachine.target Op denote) x).code s
    let body := machine s p
    fun ρ z =>
      let r := StackMachine.run denote c (ρ,z)
      body (ρ,r.1) r.2
  | _, .branch x p q =>
    let c := (compile (StackMachine.target Op denote) x).code s
    let yes := machine s p
    let no := machine s q
    fun ρ z =>
      let r := StackMachine.run denote c (ρ,z)
      if r.1 ≠ 0 then yes ρ r.2 else no ρ r.2

theorem machine_correct (t : Plan Target Γ) (ρ : Env Γ) (z : StackMachine.Stack Nat s) :
    t.machine s ρ z = (eval denote (t.pick (fun x body => .letE x body) ρ) ρ,z) := by
  induction t with
  | leaf => exact StackMachine.compile_correct denote _ _ ρ z
  | bind x p ih =>
    simp only [machine,StackMachine.compile_correct,pick]
    exact ih _
  | branch x p q ih jh =>
    simp only [machine,StackMachine.compile_correct,pick,active,decide_eq_true_eq]
    split
    · exact ih _
    · exact jh _

theorem execute_selected (p : Plan Source Γ) (ρ : Env Γ) (z : StackMachine.Stack Nat s) :
    p.emit.machine s ρ z =
      (fields (((p.select ρ).erase.run Late.journal) ρ).2,z) ∧
    p.ran ρ = (p.select ρ).run reviewer := by
  rw [machine_correct, emit_select, ran_eq, review]
  have h := (execute (p.select ρ) ρ z).1
  rw [StackMachine.compile_correct] at h
  simp only [recording] at h
  exact ⟨h,rfl⟩

theorem execute_adjust (p : Plan Source Γ) (u : Term.Sub Op Γ Δ)
    (ρ : Env Δ) (z : StackMachine.Stack Nat s) :
    (p.adjust u).emit.machine s ρ z = p.emit.machine s (Term.Sub.pull denote u ρ) z := by
  rw [(execute_selected _ _ _).1, (execute_selected p _ _).1, select_adjust]
  simp only [Source.subst,Late.subst]

end SquareKit.FinalPacket.Origin.Plan

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket
open OpenPacket (Index Env Target)
variable {Γ : Ctx} {A : Ctx → Type u}

def positive : Index Γ → Bool
  | .prim .succ _ => true
  | _ => false

theorem positive_active (x : Index Γ) (h : positive x = true) (ρ : Env Γ) : active x ρ = true := by
  unfold positive at h
  split at h
  · simp [active,eval,denote]
  · contradiction

def prune : {G : Ctx} → Plan A G → Plan A G
  | _, .leaf a => .leaf a
  | _, .bind x p => .bind x (prune p)
  | _, .branch x p q =>
    if positive x then prune p else .branch x (prune p) (prune q)

theorem prune_pick (p : Plan A Γ) (r : ∀ {G}, Index G → A (.base :: G) → A G) (ρ : Env Γ) :
    p.prune.pick r ρ = p.pick r ρ := by
  induction p with
  | leaf => rfl
  | bind _ _ ih => simp only [prune,pick,ih]
  | branch x p q ih jh =>
    simp only [prune]
    split
    · rename_i h
      rw [pick, positive_active _ h]
      exact ih ρ
    · simp only [pick,ih,jh]

theorem prune_map (p : Plan A Γ) {B : Ctx → Type v} (f : ∀ {G}, A G → B G) :
    (p.map f).prune = p.prune.map f := by
  induction p with
  | leaf => rfl
  | bind _ _ ih => simp only [map,prune,ih]
  | branch _ _ _ ih jh =>
    simp only [map,prune,ih,jh]
    split <;> rfl

theorem prune_run (p : Plan Source Γ) (ρ : Env Γ) :
    p.prune.ran ρ = p.ran ρ := by
  rw [ran_eq,ran_eq,select,select,prune_pick]

theorem prune_machine (t : Plan Target Γ) (ρ : Env Γ) {s} (z : StackMachine.Stack Nat s) :
    t.prune.machine s ρ z = t.machine s ρ z := by
  rw [machine_correct,machine_correct,prune_pick]

def route : {G : Ctx} → Plan A G → Env G → List Bool
  | _, .leaf _, _ => []
  | _, .bind x p, ρ => route p (ρ,eval denote x ρ)
  | _, .branch x p q, ρ =>
    if active x ρ then true :: route p ρ else false :: route q ρ

theorem route_emit (p : Plan Source Γ) (ρ : Env Γ) : p.emit.route ρ = p.route ρ := by
  unfold emit
  induction p with
  | leaf => rfl
  | bind _ _ ih => exact ih _
  | branch _ _ _ ih jh => simp only [map,route,ih,jh]

end SquareKit.FinalPacket.Origin.Plan

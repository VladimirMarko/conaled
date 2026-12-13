import Examples.PacketBinder
import Examples.PacketVariant
import Examples.IndependentPacket

/-! A closed grammar and proof by induction for comparison with local
extensions of the open packet interface. -/
namespace SquareKit.PacketInteraction
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet selected)
open OpenPacket (Index Env)

inductive Tree : Ctx → Type where
  | host {Γ} (x : Index Γ) : Tree Γ
  | extra {Γ} (x : Index Γ) : Tree Γ
  | bind {Γ} (x : Index Γ) (body : Tree (.base :: Γ)) : Tree Γ

namespace Tree
variable {Γ Δ : Ctx}

def meaning : {G : Ctx} → Tree G → Env G → Packet
  | _, .host x, ρ => selected (eval denote x ρ)
  | _, .extra x, ρ =>
    let k := eval denote x ρ + 1
    ⟨k, Fin.last (k+1)⟩
  | _, .bind x body, ρ => meaning body (ρ, eval denote x ρ)

def emit : {G : Ctx} → Tree G → OpenPacket.Target G
  | _, .host x => .letE (.prim .succ x) (.pair (.var .here) (.var .here))
  | _, .extra x => .letE (.prim .succ x) (.pair (.var .here) (.prim .succ (.var .here)))
  | _, .bind x body => .letE x (emit body)

theorem correct (t : Tree Γ) (ρ : Env Γ) :
    eval denote t.emit ρ = fields (t.meaning ρ) := by
  induction t with
  | host | extra => rfl
  | bind _ _ ih => exact ih _

def subst : {G H : Ctx} → Term.Sub Op G H → Tree G → Tree H
  | _, _, s, .host x => .host (Term.subst s x)
  | _, _, s, .extra x => .extra (Term.subst s x)
  | _, _, s, .bind x body => .bind (Term.subst s x) (subst (Term.liftSub s) body)

theorem emit_subst (s : Term.Sub Op Γ Δ) (t : Tree Γ) :
    (t.subst s).emit = Term.subst s t.emit := by
  induction t generalizing Δ with
  | host | extra => rfl
  | bind x body ih => exact congrArg (Term.letE (Term.subst s x)) (ih _)

theorem meaning_subst (s : Term.Sub Op Γ Δ) (t : Tree Γ) (ρ : Env Δ) :
    (t.subst s).meaning ρ = t.meaning (Term.Sub.pull denote s ρ) := by
  induction t generalizing Δ with
  | host x => exact congrArg selected (Term.Sub.eval_substitution denote s x ρ)
  | extra x =>
    exact congrArg (fun k : Nat => (⟨k+1, Fin.last (k+2)⟩ : Packet))
      (Term.Sub.eval_substitution denote s x ρ)
  | bind x body ih =>
    refine (ih (Term.liftSub s) (ρ, eval denote (Term.subst s x) ρ)).trans ?_
    apply congrArg body.meaning
    exact (Term.Sub.pull_lift denote s ρ (a := .base) _).trans
      (Prod.ext rfl (Term.Sub.eval_substitution denote s x ρ))

theorem subst_comp (s : Term.Sub Op Γ Δ) (u : Term.Sub Op Δ Θ) (t : Tree Γ) :
    (t.subst s).subst u = t.subst (Term.Sub.comp s u) := by
  induction t generalizing Δ Θ with
  | host | extra => simp only [subst, Term.subst_comp]
  | bind x body ih =>
    simp only [subst, ih, Term.subst_comp, Term.liftSub_comp]

end Tree

abbrev One : Ctx := [.base]
abbrev Two : Ctx := [.base, .base]

/-- Source x gets the older free y. A different free variable is nearer.
Extending the context introduces yet another binder. -/
def forX : Term.Sub Op One Two := Term.Sub.pair Term.Sub.terminal (.var (.there .here))

def unused (introPacket : Index Two → Tree Two) : Tree One :=
  .bind (.prim .twice (.var .here)) (introPacket (.prim .succ (.var (.there .here))))

def captured (introPacket : Index Two → Tree Two) : Tree One :=
  .bind (.prim .twice (.var .here)) (introPacket (.prim .succ (.var .here)))

theorem resolved :
    ((unused .extra).subst forX) =
      .bind (.prim .twice (.var (.there .here)))
        (.extra (.prim .succ (.var (.there (.there .here))))) := rfl

/-- Using the fresh binder is a different, equally well scoped program. -/
example : ((captured .extra).subst forX) =
    .bind (.prim .twice (.var (.there .here))) (.extra (.prim .succ (.var .here))) := rfl

def observe (p : Tree One) (y z : Nat) := fields ((p.subst forX).meaning (((), y), z))

theorem observations (y z : Nat) :
    observe (unused .host) y z = (y+2, y+2) ∧
    observe (unused .extra) y z = (y+2, y+3) ∧
    observe (captured .host) y z = (2*y+2, 2*y+2) ∧
    observe (captured .extra) y z = (2*y+2, 2*y+3) := ⟨rfl, rfl, rfl, rfl⟩

def change (p : Op .base .base) : Term.Sub Op One One :=
  Term.Sub.pair Term.Sub.terminal (.prim p (.var .here))

def twice (t : Tree One) (p q : Op .base .base) :=
  (t.subst (change p)).subst (change q)

example : observe (twice (unused .extra) .succ .twice) 2 9 = (7,8) ∧
    observe (twice (unused .extra) .twice .succ) 2 9 = (8,9) := ⟨rfl, rfl⟩

namespace Tree
open OpenPacket OpenPacket.Binder OpenPacket.Variant
variable {Γ Δ : Ctx}

/-- Integrate the two local rules without a mixed constructor. -/
def assemble : {G : Ctx} → Tree G → Program G
  | _, .host x => standard x
  | _, .extra x => lastPacket x
  | _, .bind x body => letIndex x (assemble body)

theorem target_eq (t : Tree Γ) : t.assemble.target = t.emit := by
  induction t with
  | host | extra => rfl
  | bind x body ih => exact congrArg (Term.letE x) ih

/-- The assembly recovers the independent reference on every tree. -/
theorem check (t : Tree Γ) : t.assemble = ⟨t.meaning, t.emit, t.correct⟩ :=
  Program.eq_of_target_eq t.target_eq

/-- Local proof composition. Compare with the two separate closed
inductions for emit and meaning. -/
theorem assemble_subst (s : Term.Sub Op Γ Δ) (t : Tree Γ) :
    t.assemble.reindex s = (t.subst s).assemble := by
  induction t generalizing Δ with
  | host x => exact standard_reindex s x
  | extra x => exact lastPacket_reindex s x
  | bind x body ih =>
    simp only [assemble, subst, letIndex_reindex, ih]

theorem execute (s : Term.Sub Op Γ Δ) (t : Tree Γ) (ρ : Env Δ)
    {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote
      ((compile (StackMachine.target Op denote) (t.assemble.reindex s).target).code tail)
      (ρ, z) = (fields ((t.subst s).meaning ρ), z) := by
  rw [assemble_subst, Program.execute, check]

theorem selected (s : Term.Sub Op Γ Δ) (t : Tree Γ) (ρ : Env Δ) :
    (t.assemble.reindex s).run ρ = some ((t.subst s).meaning ρ) := by
  rw [assemble_subst, Program.replay, check]

end Tree

def readFields (t : Tree One) (y z : Nat) :=
  Option.map fields ((t.assemble.reindex forX).run (((), y), z))

theorem readFields_eq (t : Tree One) (y z : Nat) :
    readFields t y z = some (observe t y z) := by
  unfold readFields
  rw [Tree.selected]
  rfl

theorem integrated (y z : Nat) :
    readFields (unused .host) y z = some (y+2, y+2) ∧
    readFields (unused .extra) y z = some (y+2, y+3) ∧
    readFields (captured .host) y z = some (2*y+2, 2*y+2) ∧
    readFields (captured .extra) y z = some (2*y+2, 2*y+3) := by
  simp only [readFields_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

example : readFields (unused .host) 2 9 = some (4,4) ∧
    readFields (unused .extra) 2 9 = some (4,5) ∧
    readFields (captured .host) 2 9 = some (6,6) ∧
    readFields (captured .extra) 2 9 = some (6,7) := integrated 2 9

/-- The original single-variable proof image fixes the payload. There
is no derivation in that fragment with the new selection. -/
theorem no_old_derivation (e : Input) (n : Nat)
    (d : DependentPairSharedFragment.Proof .source (.second e)) :
    DependentPairSharedFragment.meaning (fun _ => n) d ≠
      OpenPacket.Variant.lastChoice (IndependentPacket.key e n) := by
  rw [DependentPairSharedFragment.meaning_expected]
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self (IndependentPacket.key e n + 1))
    (congrArg (fun p : Packet => p.2.val) h)

/-- The independent-input native client *can* supply that selection.
Its typed quotation still has a free slot for the payload. -/
theorem via_independent (e : Input) (n : Nat) :
    IndependentPacket.readBack (.successor e) n (IndependentPacket.key e n + 2) =
      some (OpenPacket.Variant.lastChoice (IndependentPacket.key e n)) :=
  IndependentPacket.replay (.successor e) n (Fin.last (IndependentPacket.key e n + 2))

abbrev free : Input := .successor (.var DependentPairTheoryTransport.m)

/-- Compare the two executions with their existing native routes after
discarding the unused let. The new case uses a separate payload input. -/
theorem native_routes (y z : Nat) :
    (Tree.assemble (unused .host) |>.reindex forX).run (((), y), z) = result free y ∧
    (Tree.assemble (unused .extra) |>.reindex forX).run (((), y), z) =
      IndependentPacket.readBack (.successor free) y (y+3) := by
  rw [Tree.selected, Tree.selected, LanguagePacket.replay]
  exact ⟨rfl, (via_independent free y).symm⟩

section Supplied
open IndependentPacket

/-- An independent payload lives in the second slot. Weaken the whole
two-input target beneath a fresh binder, including its open payload. -/
def underLet (e : Input) (x : Index Two) : OpenPacket.Target Two :=
  .letE x (Term.rename (fun i => .there i) (withPayload (indexCode e)))

def runLet (e : Input) (x : Index Two) (n v : Nat) :=
  recover (StackMachine.run denote
    ((compile (StackMachine.target Op denote) (underLet e x)).code []) ((((), n), v), ())).1

theorem unused_input (e : Input) (x : Index Two) (n v : Nat) :
    runLet e x n v = readBack e n v := by
  unfold runLet readBack machine
  rw [StackMachine.compile_correct, StackMachine.compile_correct]
  exact congrArg recover (Term.eval_rename (Δ := .base :: Two) denote
    (withPayload (indexCode e)) (fun i => .there i) (((), n), v)
    ((((), n), v), eval denote x (((), n), v)) (fun _ => rfl))

theorem supplied_replay (e : Input) (x : Index Two) (n : Nat) (v : Fin (key e n + 2)) :
    runLet e x n v.val = some (direct e n v) :=
  (unused_input e x n v.val).trans (IndependentPacket.replay e n v)

example : runLet twiceThenTwo (.prim .twice (.var (.there .here))) 2 1 =
    some ⟨6, ⟨1, by decide⟩⟩ :=
  supplied_replay _ _ _ ⟨1, by decide⟩

end Supplied
end SquareKit.PacketInteraction

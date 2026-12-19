import Examples.SmoothRecoveryDatum
import SquareKit.Internal.Cubical.SmoothMotiveSubstitution

/-! Replace both endpoints of a motive and a variable for its datum.
Specialize the whole computation at the changed first point. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothMotiveInduction
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Motive SmoothRecoveryDatum

inductive Ends : Heads where
  | start : Ends (.encode .boxPath)
  | finish : Ends .boxRefl

inductive Branch : Datum.Variables where
  | argument : Branch (.encode .boxPath) .boxRefl

abbrev initial : Scope := ⟨Ends, Branch⟩
abbrev partialScope : Scope := ⟨fun _ => Empty, Pieces⟩
abbrev closed : Scope := ⟨fun _ => Empty, Closed⟩

def generic : Input initial (.encode .boxPath) .boxRefl :=
  ⟨.var Ends.start, .var Ends.finish, .var Branch.argument⟩

def supply : Substitution initial partialScope where
  heads x := by
    cases x with
    | start => exact .encodeBoxPath
    | finish => exact .box
  lines x := by cases x; exact body

def complete : Substitution partialScope closed :=
  ⟨(fun x => nomatch x), fill⟩

theorem instantiate :
    (generic.subst supply).subst complete = generic.subst (supply.paste complete) ∧
    generic.subst (supply.paste complete) = recovery closed :=
  ⟨generic.paste supply complete, rfl⟩

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)

def final : Valuation D closed :=
  ⟨(fun x => nomatch x), empty N, (fun x => nomatch x), fun x => nomatch x⟩

def middle : Valuation D partialScope :=
  ⟨(fun x => nomatch x), pieces D, (fun x => nomatch x),
    fun x => (inputs D x).typed (final D).valid⟩

def original : Valuation D initial where
  heads x := eval (middle D) (supply.heads x)
  lines := ⟨fun _ => D.recovery.leftBase.path⟩
  typed x := eval_typed (middle D) (supply.heads x)
  valid := by
    intro i j x
    cases x
    exact (openBody D).typed (middle D).valid

noncomputable def first : Acts (original D) supply (middle D) where
  heads _ := rfl
  lines x := by cases x; exact openBody D

noncomputable def second : Acts (middle D) complete (final D) :=
  ⟨(fun x => nomatch x), inputs D⟩

abbrev comparison := (first D).paste (second D)

theorem substitute :
    ∃ S : Run (original D) generic D.recovery.leftBase.path,
      value (original D) generic S = D.recovery.crisp.line ∧
      betaSquare (original D) generic S =
        betaSquare (final D) (recovery closed) D.recovery.crisp := by
  have d : Datum.Reads (Datum.diagonal D) (original D).lines generic.datum
      D.recovery.leftBase.path := .var Branch.argument
  obtain ⟨S⟩ := run (original D) generic d
  obtain ⟨J⟩ := run (final D) (generic.subst (supply.paste complete))
    ((comparison D).read (a := generic) d)
  have a := (compare_subst (comparison D) S J).2.2.2
  have e := same_recovery (final D) J
  rw [e] at a
  exact ⟨S, a⟩

theorem general :
    ∃ (r : Valuation D initial) (H : DatumLine N) (S : Run r generic H)
      (J : Run (final D) (recovery closed) H),
      value r generic S = value (final D) (recovery closed) J ∧
      betaSquare r generic S = betaSquare (final D) (recovery closed) J := by
  obtain ⟨r, ⟨h⟩⟩ := act (supply.paste complete) (final D)
  obtain ⟨H, _, _, S, J, v, b⟩ := apply_subst h generic
  exact ⟨r, H, S, J, v, b⟩

open SmoothPathInstance
variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes))
    (η : Env F ρ B (stage SmoothOpenCode.A.flat.flat))
    (w : PathTerm.Maps N K Unit) (o : PathTerm.Valid ρ B η last w)

theorem changed :
    let a := successive ρ B η w o
    let b := direct ρ B η w o
    let e := AtType.recover_along D.based.laws D.recovery.branch
    ∃ S : Run (original D) generic D.recovery.leftBase.path,
      (value (original D) generic S).reindex (delta a.path) = b.recovery D ∧
      (betaSquare (original D) generic S).reindex (cylinderMap (delta a.left)) =
        e.line (b.recoveryBeta D).traceMap ∧
      (value (original D) generic S).atEnd true = Flat.inner N.code.innerCode ∧
      (betaSquare (original D) generic S).reindex (Vertical.insert _ true) =
        D.recovery.leftBase.path := by
  intro a b e
  have h : a = b := agree ρ B η w o
  obtain ⟨S, v, k⟩ := substitute D
  refine ⟨S, ?_, ?_, (output _ _ S).2.2, (computation _ _ S).2⟩
  · rw [v, h]
  · rw [k, h]
    exact (e.line_pre D.recovery.crisp.term.beta.traceMap (cylinderMap (delta b.left))).symm

end Examples.SmoothMotiveInduction

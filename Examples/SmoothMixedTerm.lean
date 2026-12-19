import Examples.SmoothOrdinaryTerm
import Examples.SmoothPathTerm
import SquareKit.Internal.Cubical.SmoothMixedEvaluation

/-! Use a crisp path in an ordinary replacement while the ordinary
variables and both endpoints are still free. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothMixedTerm
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling PathCode OrdinaryTerm SmoothPathTerm
open SmoothOrdinaryTerm (Both Neither)
open SmoothOpenCode (finish)

abbrev initial : Declarations start Both := fun _ i => (pairAt i).box
abbrev nextAt : Declarations middle Both := fun _ i => (midway i).box
abbrev last : Declarations finish Neither := fun _ i => nomatch i

def change : MixedAssignment initial pairAt nextAt midway changeTyped :=
  .make keep (fun s => match s with
    | .code => fun _ => boxPath Both (.var ())
    | .path => fun _ => .decode (.var (.inl ())))
    (by intro s i; cases s <;> exact .refl _)

def endAt : MixedAssignment nextAt midway last doneAt collapseTyped :=
  .make close (fun s _ => .refl s (boxed SmoothOpenCode.diagonal)) (fun _ _ => .refl _)

abbrev c : Term start (WithPaths Both Unit) .code := .var (.inl ())

theorem units {s} (t : Term start (WithPaths Both Unit) s) :
    t.subst (MixedAssignment.identity initial pairAt).ordinary = t :=
  t.unit (declarations initial pairAt)

theorem separation (f : MixedAssignment initial pairAt nextAt midway changeTyped) :
    f.ordinary.value .code (.inr ()) ≠ .encode (.var ()) ∧
    f.ordinary.value .code (.inr ()) ≠ .var (.inl ()) := by
  refine ⟨f.reject () (.var ()), ?_⟩
  rw [f.on_box]
  exact boxPath_ne_var _ _

theorem diagonal_box :
    (boxPath Both free).subst (change.paste endAt).ordinary =
      .refl .code (boxed SmoothOpenCode.diagonal) :=
  (change.paste endAt).box_subst free

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {D : N.Decoder E} (R : OrdinaryRecovery D)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes)) (η : Env F ρ B middle)
    (w : Maps N X Both) (z : PathTerm.Maps N K Unit)

theorem open_box :
    let b := values ρ w z
    let a := ρ ≫ delta (z ())
    eval R ρ B η b (c.subst change.ordinary) = a ≫ PathTerm.leaf N ∧
    eval R ρ B η b (c.decode.subst change.ordinary) = a ≫ D.branch.value ≫ D.along ∧
    recovery R ρ B η b (c.subst change.ordinary) =
      (D.recovery.crisp.line.reindex a).post N.code.outerCode.unit :=
  ⟨eval_boxPath R ρ B η w z (.var ()), decode_boxPath R ρ B η w z (.var ()),
    recover_boxPath R ρ B η w z (.var ())⟩

theorem open_subst (o : Valid ρ B η nextAt w) (p : PathTerm.Valid ρ B η midway z)
    {s} (t : Term start (WithPaths Both Unit) s) :
    let a := Sub.act F ρ B η changeTyped
    let b := values ρ (change.act R ρ B η w z) (keep.act ρ B η z)
    Valid ρ _ a (declarations initial pairAt) b ∧
    eval R ρ B η (values ρ w z) (t.subst change.ordinary) = eval R ρ _ a b t ∧
    recovery R ρ B η (values ρ w z) (t.subst change.ordinary) = recovery R ρ _ a b t := by
  obtain ⟨i, j⟩ := change.valid R ρ B η w z o p
  exact ⟨valid_values ρ _ _ _ _ i j, change.subst R ρ B η w z t⟩

theorem pull {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    (π : Y ⟶ δ L) (k : L ⟶ K) (j : Y ⟶ X) (e : j ≫ ρ = π ≫ delta k)
    {s} (t : Term middle (WithPaths Both Unit) s) :
    recovery R π _ (Env.pre F ρ B π k j e η)
      (values π (OrdinaryTerm.restrict j w) (PathTerm.restrict k z)) t =
      (recovery R ρ B η (values ρ w z) t).reindex j := by
  rw [values_pre ρ w z π k j e]
  exact recovery_pre R ρ B η _ π k j e t

variable (ζ : Env F ρ B finish)
theorem twice :
    let r := SmoothOrdinaryTerm.empty N X
    let q := SmoothPathTerm.empty N K
    change.act R ρ _ (Sub.act F ρ B ζ collapseTyped) (endAt.act R ρ B ζ r q) (close.act ρ B ζ q) =
      (change.paste endAt).act R ρ B ζ r q :=
  change.act_paste R ρ endAt B ζ _ _

end Examples.SmoothMixedTerm

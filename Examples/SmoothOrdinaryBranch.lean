import Examples.SmoothMatchBody
import Examples.SmoothOrdinaryTerm
import SquareKit.Internal.Cubical.SmoothOrdinaryMatch

/-! Compute encode (decode c) for c depending on the fresh crisp
variable and a free ordinary endpoint. Then replace c by encode p. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOrdinaryBranch
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling PathCode OrdinaryTerm SmoothOpenCode
open SmoothOrdinaryTerm (Both)

abbrev initial : Declarations (extend start .crisp A) Both :=
  fun _ => SmoothMatchBody.declarations
abbrev nextAt : Declarations (extend middle .crisp A.flat) Both :=
  fun _ => SmoothMatchBody.afterFirst
abbrev last : Declarations (extend finish .crisp A.flat.flat) Both :=
  fun _ => SmoothMatchBody.afterSecond

def branch : Match A initial where
  motive := SmoothMatchBody.openMatch.motive
  branch := .encode (.decode (.var ()))
  typed := .refl _

def keep : Assignment initial nextAt (firstTyped.lift .crisp A) where
  value _ := .var
  typed _ _ := .refl _

def cross : Assignment nextAt last (secondTyped.lift .crisp A.flat) where
  value
    | .code, _ => .encode (.var ())
    | .path, _ => .decode (.var ())
  typed k _ := by cases k <;> exact .refl _

abbrev later := branch.replace firstTyped keep
abbrev finalMatch := later.replace secondTyped cross

theorem under_either (j : Flat.Source.Zone) {s} (m : Term start Both s) :
    (m.wk j A).subst (SmoothOrdinaryTerm.cross.lift j A) =
      (m.subst SmoothOrdinaryTerm.cross).wk j A.flat :=
  m.lift_wk j A SmoothOrdinaryTerm.cross

theorem plugged :
    finalMatch.branch.subst (Assignment.plug diagonal last) =
      (later.branch.subst (Assignment.plug pivot nextAt)).subst
        (cross.instantiate pivot secondTyped) :=
  later.branch.lift_plug pivot secondTyped cross

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {D : N.Decoder E} (R : OrdinaryRecovery D)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (B : Unit → (K ⟶ F.codes)) (η : Env F ρ B middle)
    (w : Maps N (pullback ρ (delta (Binder.project F B A.flat))) Both)
    (o : Valid _ _ (Binder.valuation F ρ B η A.flat) nextAt w) (V₀ : CodeElim.Rule F)

include o in
theorem open_match :
    let γ := Sub.act F ρ B η firstTyped
    let v := Branch.act ρ B η firstTyped A R keep w
    let y := Branch.atArgument ρ B η A.flat w pivot
    ∃ (L : branch.Computation ρ _ γ R v V₀) (H : later.Computation ρ B η R w V₀),
      Valid ρ B η (atPoint pivot nextAt) y ∧
      branch.termAt ρ _ γ R v V₀ left L = later.termAt ρ B η R w V₀ (boxed pivot) H ∧
      later.termAt ρ B η R w V₀ (boxed pivot) H = (y .code () ≫ D.decode) ≫ D.laws.inv := by
  intro γ v y
  obtain ⟨L⟩ := branch.calculate ρ _ γ R v V₀ (Branch.act_valid ρ B η firstTyped A R keep w o)
  obtain ⟨H⟩ := later.calculate ρ B η R w V₀ o
  exact ⟨L, H, Branch.valid_at ρ B η A.flat w pivot o,
    (branch.term_subst ρ B η firstTyped R keep w V₀ left L H).symm,
    later.compute ρ B η R w pivot V₀ o H⟩

variable (ζ : Env F ρ B finish)
    (y : Maps N (pullback ρ (delta (Binder.project F B A.flat.flat))) Both)
    (p : Valid _ _ (Binder.valuation F ρ B ζ A.flat.flat) last y)

theorem lines {s} (t : Term (extend middle .crisp A.flat) Both s) :
    let γ := Sub.act F ρ B ζ secondTyped
    let v := Branch.act ρ B ζ secondTyped A.flat R cross y
    recovery R _ _ (Binder.valuation F ρ B ζ A.flat.flat) y (t.subst cross) =
      (recovery R _ _ (Binder.valuation F ρ _ γ A.flat) v t).reindex
        (CodeElim.Body.forward second ρ B A.flat) :=
  Branch.act_recovery ρ B ζ secondTyped A.flat R cross y t

theorem plugged_recovery {s} (t : Term (extend middle .crisp A.flat) Both s) :
    let a := Branch.atArgument ρ B ζ A.flat.flat y diagonal
    recovery R ρ B ζ a ((t.subst cross).subst (Assignment.plug diagonal last)) =
      recovery R ρ B ζ a ((t.subst (Assignment.plug pivot nextAt)).subst
        (cross.instantiate pivot secondTyped)) :=
  congrArg (recovery R ρ B ζ (Branch.atArgument ρ B ζ A.flat.flat y diagonal))
    (t.lift_plug pivot secondTyped cross)

include p in
theorem twice :
    let γ := Sub.act F ρ B ζ secondTyped
    let v := Branch.act ρ B ζ secondTyped A.flat R cross y
    let ξ := Sub.act F ρ _ γ firstTyped
    let x := Branch.act ρ _ γ firstTyped A R keep v
    let a := Branch.atArgument ρ B ζ A.flat.flat y diagonal
    ∃ L : branch.Computation ρ _ ξ R x V₀,
      branch.termAt ρ _ ξ R x V₀ left L =
        eval R ρ B ζ a ((later.branch.subst (Assignment.plug pivot nextAt)).subst
          (cross.instantiate pivot secondTyped)) := by
  intro γ v ξ x a
  obtain ⟨L, H, _, e, _⟩ := open_match R ρ _ γ v (Branch.act_valid ρ B ζ secondTyped A.flat R cross y p) V₀
  obtain ⟨J⟩ := finalMatch.calculate ρ B ζ R y V₀ p
  refine ⟨L, e.trans ?_⟩
  refine (later.term_subst ρ B ζ secondTyped R cross y V₀ (boxed pivot) H J).symm.trans ?_
  rw [← plugged]
  exact finalMatch.compute ρ B ζ R y diagonal V₀ p J

end Examples.SmoothOrdinaryBranch

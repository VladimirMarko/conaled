import SquareKit.Internal.Cubical.SmoothOrdinarySubstitution
import SquareKit.Internal.Cubical.SmoothPartialDecode

/-! Lift the interpreted ordinary path itself to the path space of
the partial Code family. Encoding computes by transport on this lift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat PathCode
universe u v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Kind → Type v} {s : Kind}
variable {P : Declarations Γ I} {Q : Declarations Δ J} {S : Declarations Θ L}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ}
    (f : Assignment P Q h) (k : Assignment Q S g)
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (R : OrdinaryRecovery D) {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ)
open CodeElim Recenter
variable (w : Maps N X I) (o : Valid ρ A η P w) (C : N.PartialCode)

include o in
theorem by_transport (t : Term Γ I .path) :
    let c := t.boundary P
    let m := c.left
    let a := PartialCode.arguments ρ A η m
    let b := PartialCode.pointOver ρ A η m
    ∃ (j : pullback Decoding.localMap (C.family ρ A η m) ⟶ N.code.outerCode.space)
      (e : N.code.outerCode.name.Restricts (decodeName (C.family ρ A η m)) a j)
      (i : (singleton b).total ⟶ (basedPaths F).total)
      (x : X ⟶ (singleton b).total),
      IsPullback i (singleton b).display (pairPaths F.family) a ∧
      x ≫ i = eval R ρ A η w t ∧
      x ≫ (singleton b).display = atTerm F ρ A η c.ty c.right ∧
      ((singleton b).line x).post a = (basedPaths F).line (eval R ρ A η w t) ∧
      C.seed ρ A η m D e ≫ j = eval R ρ A η w (.refl .code m) ∧
      eval R ρ A η w t.encode = (x ≫ (C.transport ρ A η m D e).atEnd true) ≫ j ∧
      recovery R ρ A η w t = ((PathCode.motive D).line (R.induction.lift.atEnd true)).reindex (x ≫ i) := by
  intro c m a b
  obtain ⟨j, e⟩ := C.decoded ρ A η m
  obtain ⟨i, p, l, d⟩ := C.encode ρ A η m D e
  have h : eval R ρ A η w t ≫ pairPaths F.family = atTerm F ρ A η c.ty c.right ≫ a :=
    (eval_over R ρ A η w o t).trans (PartialCode.atTerm_arguments ρ A η m c.right).symm
  let x := p.lift _ _ h
  have y : x ≫ i = eval R ρ A η w t := p.lift_fst _ _ _
  refine ⟨j, e, i, x, p, y, p.lift_snd _ _ _, ?_, C.seed_map ρ A η m D e, ?_, ?_⟩
  · rw [← y, Vertical.Along.line_pre, l]
    have z := (singleton b).line_pre (𝟙 _) x
    rw [Category.comp_id] at z
    exact congrArg (Line.post · a) z
  · exact (congrArg (· ≫ D.laws.inv) y.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (x ≫ ·) d.symm).trans (Category.assoc _ _ _).symm))
  · exact (congrArg R.laws.right.reindex y.symm).trans
      (congrArg (Line.reindex · (x ≫ i)) R.right)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.OrdinaryTerm

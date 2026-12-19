import SquareKit.Internal.Cubical.SmoothPathValuation

/-! Box a crisp path at the two named leaves. Its ordinary Code
interpretation has the boxed endpoints and decodes by the fixed branch. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed
universe u v
variable {α β γ : Type v} {V W Z : Names.{v}} {Γ : Context α V} {Δ : Context β W} {Θ : Context γ Z}
    {σ : Sub α β V W} {τ : Sub β γ W Z} {I J L : Type v}
    {P : I → PathBoundary Γ} {Q : J → PathBoundary Δ} {S : L → PathBoundary Θ}
    {h : σ.Typed Γ Δ} {g : τ.Typed Δ Θ} (f : Assignment P Q h) (r : Assignment Q S g)
    {F : FlatCodes.{u+1}} {N : PathCode F}
    {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}} (ρ : X ⟶ δ K)
    (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ)
    (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ)

variable (w : Maps N K I) (v : Maps N K J)
abbrev leaf (N : PathCode F) := Flat.inner N.code.innerCode ≫ N.code.outerCode.unit
abbrev boxMaps : CodeTerm.Maps N X I := fun i => ρ ≫ delta (w i) ≫ leaf N

theorem leaf_over (N : PathCode F) :
    leaf N ≫ N.code.outerCode.display =
      delta (index N) ≫ Flat.box N.q ≫ N.code.first := by
  have h := N.code.restrict.square.w
  erw [leaf, Flat.inner, Category.assoc (Flat.box _) _ N.code.outerCode.unit, Category.assoc, h,
    ← Category.assoc]

theorem Valid.box (o : Valid ρ A η P w) :
    CodeTerm.Valid ρ A η (fun i => (P i).box) (boxMaps ρ w) := by
  intro i
  have a := (o i).1
  have b := (o i).2
  change (ρ ≫ delta (w i) ≫ leaf N) ≫ _ = _
  erw [Category.assoc, Category.assoc, leaf_over]
  apply pullback.hom_ext
  · erw [Category.assoc, Category.assoc, Category.assoc, N.code.left,
      CodeTerm.argsAt, pair, pullback.lift_fst, endpoint_box]
    exact congrArg (fun t => ρ ≫ delta t ≫ Flat.box F.family) a
  · erw [Category.assoc, Category.assoc, Category.assoc, N.code.right,
      CodeTerm.argsAt, pair, pullback.lift_snd, endpoint_box]
    exact congrArg (fun t => ρ ≫ delta t ≫ Flat.box F.family) b

variable {E : N.InductionAt} (D : N.Decoder E)

theorem eval_box (m : PathTerm Γ I) :
    CodeTerm.eval ρ A η (PathCode.reflexivity D) (boxMaps ρ w) m.box =
      ρ ≫ delta (eval ρ A η w m) ≫ leaf N := by
  cases m with
  | var => rfl
  | refl t =>
    change (endpoint F ρ A η (boxed t) ≫ D.sectionMap) = _
    refine (congrArg (· ≫ D.sectionMap) (endpoint_box F ρ A η t)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    apply congrArg (ρ ≫ ·)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Flat.raw.map (t.eval F ρ A η).val ≫ ·) D.center.symm).trans ?_
    rw [Flat.centerCode, D.path]
    rfl

theorem decode_box (m : PathTerm Γ I) :
    PathCode.decoded D ρ A η (boxMaps ρ w) m.box =
      ρ ≫ delta (eval ρ A η w m) ≫ D.branch.value ≫ D.along := by
  refine (congrArg (· ≫ D.decode) (eval_box ρ A η w D m)).trans ?_
  erw [Category.assoc, Category.assoc, leaf, D.box_path]

theorem recover_box (m : PathTerm Γ I) :
    PathCode.recovery D ρ A η (boxMaps ρ w) m.box =
      (D.recovery.crisp.line.reindex (ρ ≫ delta (eval ρ A η w m))).post N.code.outerCode.unit := by
  refine (congrArg D.laws.left.reindex (eval_box ρ A η w D m)).trans ?_
  rw [← D.recovery.left]
  exact congrArg (fun L => Line.reindex L (ρ ≫ delta (eval ρ A η w m) ≫ Flat.inner N.code.innerCode))
    D.restricts.left.symm

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm

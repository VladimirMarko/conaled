import SquareKit.Internal.Cubical.SmoothMatchLift
import SquareKit.Internal.Cubical.SmoothMatchComputation

/-! Substitution for the whole match at a fixed local elimination rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source
universe u v
variable {α : Type v} {V : Names.{v}} {Γ : Context α V} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (F : FlatCodes.{u+1}) (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes))
    (η : Env F ρ D Γ) (b : Ty α)

namespace CodeElim
variable {L : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ L)
    (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k)
    {β : Type v} {W : Names.{v}} {Δ : Context β W} {σ : Sub α β V W} (h : σ.Typed Γ Δ)
    (E : β → (L ⟶ F.codes)) (ζ : Env F π E Δ)
    (ht : ∀ x, (σ.types x).eval F E = k ≫ D x)
    (hv : ∀ i y, ((h i y).eval F π E ζ).val =
      change π ρ k f i ≫ (η i y).val)

variable {F ρ D π k f E}

open CodeTerm
variable {I M : Type v} {P : I → Boundary Γ} {Q : M → Boundary Δ}
    {N : PathCode F} (R : Reflexivity N) (w : Maps N X I) (v : Maps N Y M)
    (l : Assignment P Q h) (hw : ∀ i, eval π E ζ R v (l.value i) = f ≫ w i)
    {b} (T : Elim P b)

include hv hw in
theorem run_change (t : CodeTerm (extend Γ .crisp b) I) :
    CodeTerm.run π E ζ R v _ (t.subst (l.lift .crisp b)) =
      onRaw b e ht ≫ CodeTerm.run ρ D η R w b t := by
  cases t with
  | var i =>
    refine (eval_wk _ _ (Binder.prior F π E ζ (b.subst σ.types)) R _
      (Binder.head F π E (b.subst σ.types)) (l.value i)).trans ?_
    refine (eval_pre π E ζ R v _ _ _ pullback.condition (l.value i)).trans ?_
    rw [hw]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ w i) (raw_drop b e ht)).trans (Category.assoc _ _ _))).symm
  | refl t =>
    refine (congrArg (· ≫ R.sectionMap) (restrict_endpoint F _ _ (Binder.valuation F ρ D η b)
      _ _ _ (raw_base b e ht) (h.lift .crisp b) _ _ (raw_type b ht)
      (raw_variable η b e h ζ ht hv) t)).trans ?_
    exact Category.assoc _ _ _

include hv in
theorem motive_change :
    argsAt _ _ (environment F π E ζ (b.subst σ.types)) (T.subst h l).motive =
      onSpace b e ht ≫ argsAt _ _ (environment F ρ D η b) T.motive :=
  restrict_pair _ _ _ _ _ _ _ (space_over b e ht) (h.lift .ordinary b.flat) _ _ ht
    (space_variable η b e h ζ ht hv) T.motive

variable {z : Raw α V .ordinary} (m : HasType Γ z b.flat)

include hv in
theorem term_square :
    atTerm F π E ζ _ (m.subst h) ≫ onSpace b e ht = f ≫ atTerm F ρ D η b m := by
  apply pullback.hom_ext
  · erw [Category.assoc, space_drop, ← Category.assoc, atTerm_over, Category.id_comp,
      Category.assoc, atTerm_over, Category.comp_id]
  · erw [Category.assoc, space_label, Category.assoc]
    erw [atTerm, pullback.lift_snd, atTerm, pullback.lift_snd]
    exact restrict_endpoint F ρ D η π k f e h E ζ ht hv m

namespace Body
variable {U : I → Boundary (extend Γ .crisp b)}
    {Z : M → Boundary (extend Δ .crisp (b.subst σ.types))}
    (B : Body b U) (r : Assignment U Z (h.lift .crisp b))
    (x : Maps N (pullback ρ (delta (Binder.project F D b))) I)
    (y : Maps N (pullback π (delta (Binder.project F E (b.subst σ.types)))) M)

include hv in
theorem compare (V₀ : Rule F) (J : Computation ρ D η R x B V₀)
    (H : Computation π E ζ R y (B.replace h r) V₀)
    (u : eval _ _ (Binder.valuation F π E ζ (b.subst σ.types)) R y (B.branch.subst r) =
      onRaw b e ht ≫ eval _ _ (Binder.valuation F ρ D η b) R x B.branch) :
    termAt π E ζ (m.subst h) R y (B.replace h r) V₀ H =
      f ≫ termAt ρ D η m R x B V₀ J := by
  have p := restrict_pair _ _ _ _ _ _ _ (space_over b e ht) (h.lift .ordinary b.flat) _ _
    ht (space_variable η b e h ζ ht hv) B.motive
  have a := SectionSpace.Run.natural J H (code_change b e ht) (raw_drop b e ht)
    (raw_label b e ht) (space_drop b e ht) (space_label b e ht)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ N.code.outerCode.front) u.symm))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.code.outerCode.code) p.symm))
  apply N.code.outerCode.decoded.hom_ext
  · refine (term_front _ _ _ _ _ _ _ _ H).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (f ≫ ·) (term_front _ _ _ _ _ _ _ _ J))).symm
    refine (congrArg (atTerm F π E ζ _ (m.subst h) ≫ ·) a).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ J.result.value) (term_square η e h ζ ht hv m)).trans (Category.assoc _ _ _))
  · refine (term_over _ _ _ _ _ _ _ _ H).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (f ≫ ·) (term_over _ _ _ _ _ _ _ _ J))).symm
    refine (atTerm_pair F π E ζ _ (m.subst h) (B.replace h r).motive).trans ?_
    refine (congrArg (atTerm F π E ζ _ (m.subst h) ≫ ·) p).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ argsAt _ _ (environment F ρ D η b) B.motive)
      (term_square η e h ζ ht hv m)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (atTerm_pair F ρ D η b m B.motive).symm)

end Body

variable (V₀ : Rule F) (J : Computation ρ D η R w T V₀)
    (H : Computation π E ζ R v (T.subst h l) V₀)
include e ht hv hw in
theorem term_change :
    termAt π E ζ (m.subst h) R v (T.subst h l) V₀ H =
      f ≫ termAt ρ D η m R w T V₀ J := by
  exact Body.compare η e h ζ ht hv R m T (l.lift .crisp b) _ _ V₀ J H
    (run_change η e h ζ ht hv R w v l hw T.branch)

theorem term_subst
    (G : Computation π _ (Sub.act F π E ζ h) R (l.act π E ζ R v) T V₀) :
    termAt π E ζ (m.subst h) R v (T.subst h l) V₀ H =
      termAt π _ (Sub.act F π E ζ h) m R (l.act π E ζ R v) T V₀ G := by
  refine (term_change (Sub.act F π E ζ h) (k := 𝟙 _) (f := 𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) h ζ
    (fun _ => (Category.id_comp _).symm) ?_ R _ v l (fun _ => (Category.id_comp _).symm)
    T m V₀ G H).trans (Category.id_comp _)
  intro i y
  cases i <;> exact (Category.id_comp _).symm

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax

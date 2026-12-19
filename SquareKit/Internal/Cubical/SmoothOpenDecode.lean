import SquareKit.Internal.Cubical.SmoothNamedTrace
import SquareKit.Internal.Cubical.SmoothCodeValuation

/-! Use the same induction for the comparison on open Code and
its restriction on boxed paths. Keep both matches of the family. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter CodeTerm
universe u v
variable {F : FlatCodes.{u+1}} (C₀ : LocalCode F.operations Decoding.decoderOps.{u})
    (N : PathCode F)
abbrev InductionAt :=
  AtType (F.family.app here) (Marked.projection N.q N.t N.ends) N.marked.reflIndex
variable (E : N.InductionAt)

abbrev Decoder := Named.Comparison F.operations N.small N.h N.marked N.branch N.code E

abbrev Induces := Named.Induces F.operations N.h N.marked C₀ N.branch N.code E

def Realized : Prop :=
    ∃ (N : PathCode F) (E : N.InductionAt), ByElimination N.h N.branch N.code ∧
      N.Induces C₀ E ∧ Nonempty (N.Decoder E)

theorem realize (s : SmallFibers.{u+1,u} F.family) : Realized C₀ := by
  let h := IsPullback.of_hasPullback F.family (delta (F.family.app here))
  let q := pullback.snd F.family (delta (F.family.app here))
  have a : IsPullback (pullback.fst F.family (delta (F.family.app here))) q F.family
      (Flat.raw.map F.family ≫ Flat.eval (δ F.codes)) := by
    erw [Flat.eval_constant, Category.comp_id]
    exact h
  obtain ⟨x, b₀, w, M⟩ := Triple.generic a (IsPullback.of_hasPullback q (delta (q.app here)))
  obtain ⟨N, E, W, H, D⟩ :=
    Named.realize F.operations s h w M C₀ (Types.flatten (Types.path h M F.operations s))
  exact ⟨⟨s, _, _, _, _, x, h, w, _, _, b₀, M, N⟩, E, W, H, D⟩

variable {N E} (D : N.Decoder E)

def reflexivity : Reflexivity N :=
  ⟨D.sectionMap, D.over, D.computes⟩

variable {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}} (ρ : X ⟶ δ K)
    {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {h : σ.Typed Γ Δ} {I L : Type v}
    (A : α → (K ⟶ F.codes)) (η : Env F ρ A Γ) (w : Maps N X I)
    (m : CodeTerm Γ I) {P : I → Boundary Γ} {Q : L → Boundary Δ}

abbrev read := eval ρ A η (reflexivity D) w m
abbrev decoded := read D ρ A η w m ≫ D.decode
abbrev recovery := D.laws.left.reindex (read D ρ A η w m)

theorem decoded_over (o : Valid ρ A η P w) :
    decoded D ρ A η w m ≫ pairPaths F.family = argsAt ρ A η (m.boundary P) := by
  erw [decoded, Category.assoc, D.laws.over]
  exact eval_over ρ A η (reflexivity D) w o m

theorem recover :
    (recovery D ρ A η w m).atEnd false = decoded D ρ A η w m ≫ D.laws.inv ∧
    (recovery D ρ A η w m).atEnd true = read D ρ A η w m := by
  constructor
  · exact (congrArg (read D ρ A η w m ≫ ·) D.laws.left_start).trans (Category.assoc _ _ _).symm
  · exact (congrArg (read D ρ A η w m ≫ ·) D.laws.left_finish).trans (Category.comp_id _)

variable (B : β → (K ⟶ F.codes)) (ζ : Env F ρ B Δ) (v : Maps N X L) (l : Assignment P Q h)
theorem decoded_subst :
    decoded D ρ B ζ v (m.subst l) =
      decoded D ρ _ (Sub.act F ρ B ζ h) (l.act ρ B ζ (reflexivity D) v) m ∧
    recovery D ρ B ζ v (m.subst l) =
      recovery D ρ _ (Sub.act F ρ B ζ h) (l.act ρ B ζ (reflexivity D) v) m := by
  have e := eval_subst l ρ B ζ (reflexivity D) v m
  exact ⟨congrArg (· ≫ D.decode) e, congrArg D.laws.left.reindex e⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode

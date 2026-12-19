import SquareKit.Internal.Cubical.SmoothCongCounit
import SquareKit.Internal.Cubical.SmoothOrdinaryBoxes
import SquareKit.Internal.Cubical.SmoothEquivProjection

/-! Represent comparison using the right recovery obtained by ordinary
path induction. The counit line uses this very forward map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {I : Slots.{u} C} {J : Slots.{u} D}
    {A : C} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ) (w : Inputs I G ρ)
    {P : Ends Γ I} {Q : Ends Δ J} {r : Assignment Γ Δ F} (a : Sub P Q r)
    {M' : D ⥤ Over (δ K)} (B₀ : Diagram Z M')
    (η : Valuation Δ M' σ ρ) (v : Inputs J B₀ ρ)
    {O : OrdinaryRecovery H} {B : O.Boxes Z}
    (S : B.AtFiber (G.fiber A))

theorem Diagram.internal :
    let Y := G.fiber A
    ∃ z : EquivalenceSpace.ProofAt (IsPullback.of_id_fst (f := Flat.source Y.t Y.ends))
        (IsPullback.of_id_fst (f := Flat.target Y.t Y.ends)) Y.U.laws.over,
      EquivalenceSpace.ReadsCenter z.val Y.U.laws.inv S.comparison.laws.right := by
  intro Y
  let Q := ((G.ops A).pull Y.first).pull Y.M.square
  obtain ⟨z, e, c⟩ := EquivalenceSpace.represents_center S.comparison.laws
    (targetOps Y.M.over Q.lawful).lawful (sourceOps Y.M.over Q.lawful).lawful
  refine ⟨EquivalenceSpace.Represents.snd _ _ e, ?_⟩
  exact S.replacement.inv ▸ c

namespace Arg
variable (t : Arg Γ I A .ordinary)

def recover := S.comparison.laws.left.reindex (t.eval G γ w)

theorem recover_laws (o : Valid G γ w P) :
    (t.recover G γ w S).Above (G.base A .ordinary) (Line.const (ρ ≫ delta (G.pair γ (t.endAt P)))) ∧
    (t.recover G γ w S).atEnd false = t.decode G γ w ≫ (G.fiber A).U.laws.inv ∧
    (t.recover G γ w S).atEnd true = t.eval G γ w := by
  have e : t.recover G γ w S = (G.fiber A).U.laws.left.reindex (t.eval G γ w) :=
    congrArg (fun H => Line.reindex H (t.eval G γ w)) S.replacement.left
  rw [e]
  refine ⟨?_, congrArg (t.eval G γ w ≫ ·) (G.fiber A).U.laws.left_start,
    (congrArg (t.eval G γ w ≫ ·) (G.fiber A).U.laws.left_finish).trans (Category.comp_id _)⟩
  intro Y j x k
  exact ((G.fiber A).U.laws.left_over (atLabel (t.eval G γ w) x) k).trans
    (congrArg (fun m => atLabel m x) (t.typed G γ w P o))

theorem recover_subst (S' : B.AtFiber (B₀.fiber (F.obj A))) :
    (t.subst a).recover B₀ η v S' =
      t.recover (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) S' := by
  rw [recover, eval_subst]
  rfl

theorem recover_pre {J' : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ J'}
    (k : J' ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    t.recover G (precompose M γ k m e) (w.pre G π k m) S = (t.recover G γ w S).reindex m := by
  rw [recover, eval_pre]
  rfl

end Arg
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

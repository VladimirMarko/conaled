import SquareKit.Internal.Cubical.SmoothCongHomotopy

/-! Apply the same homotopy before and after replacing the two
function words and the input. Compute on a weakened crisp box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {A B : C} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ)
    (f g : A ⟶ B) {U : Line (M.obj A).left (M.obj B).left} (R : G.Homotopy f g U)
    (x : Term Γ A .crisp .atom) (t : Term Γ A .ordinary .flat)

namespace Diagram

def pathAt := delta (G.point γ x) ≫ R.path

theorem pathAt_over :
    G.pathAt γ f g R x ≫ G.base B .crisp =
      delta (G.pair γ (fun j => x.apply (if j then g else f))) := by
  let y := R.path ≫ proj (G.fiber B).t (G.fiber B).ends
  have k : y = delta (y.app here) := (raw_eval y).symm.trans (Category.comp_id _)
  change (delta (G.point γ x) ≫ R.path) ≫ proj _ _ = _
  rw [Category.assoc, show R.path ≫ proj _ _ = _ from k]
  refine congrArg delta (G.pair_unique γ (fun j => x.apply (if j then g else f))
    (t := G.point γ x ≫ y.app here) ?_ ?_)
  · exact (Category.assoc _ _ _).trans (congrArg (G.point γ x ≫ ·) (NatTrans.congr_app R.first here))
  · exact (Category.assoc _ _ _).trans (congrArg (G.point γ x ≫ ·) (NatTrans.congr_app R.second here))

theorem pathAt_reads :
    ((Vertical.eval (G.pathAt γ f g R x)).post (G.fiber B).j).post (G.fiber B).l =
      U.reindex (x.eval M G.ops γ).val := by
  refine (congrArg (fun W => Line.reindex W (delta (G.point γ x))) R.reads).trans ?_
  exact congrArg U.reindex (raw_eval (x.eval M G.ops γ).val)

def liftAt := R.line.reindex (t.eval M G.ops γ).val

theorem liftAt_laws :
    (G.liftAt γ f g R t).Above (display (M.obj B).hom) (Line.const (ρ ≫ delta σ)) ∧
    (G.liftAt γ f g R t).atEnd false = ((t.map f).eval M G.ops γ).val ∧
    (G.liftAt γ f g R t).atEnd true = ((t.map g).eval M G.ops γ).val := by
  refine ⟨?_, congrArg ((t.eval M G.ops γ).val ≫ ·) R.start,
    congrArg ((t.eval M G.ops γ).val ≫ ·) R.finish⟩
  intro P I z j
  exact (R.above (atLabel (t.eval M G.ops γ).val z) j).trans
    (congrArg (fun w => atLabel w z) (t.eval M G.ops γ).property)

theorem liftAt_box :
    G.liftAt γ f g R x.box.weaken =
      (((G.fiber B).boxed (G.pathAt γ f g R x)).post (Flat.change (G.fiber B).first)).reindex ρ :=
  congrArg (fun W => Line.reindex W (ρ ≫ delta (G.point γ x))) R.branch

variable (r : Assignment Γ Δ F) {M' : D ⥤ Over (δ K)} (J : Diagram Z M')
    (η : Valuation Δ M' σ ρ) {V : Line (M'.obj (F.obj A)).left (M'.obj (F.obj B)).left}
    (S : J.Homotopy (F.map f) (F.map g) V)

theorem pathAt_subst :
    J.pathAt η (F.map f) (F.map g) S (x.subst r) =
      (J.pre F).pathAt (act r M' J.ops η) f g S x := by
  rw [pathAt, point, Term.eval_subst]
  rfl

theorem liftAt_subst :
    J.liftAt η (F.map f) (F.map g) S (t.subst r) =
      (J.pre F).liftAt (act r M' J.ops η) f g S t := by
  rw [liftAt, Term.eval_subst]
  rfl

variable {O : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ O}
    (k : O ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k)

theorem pathAt_pre :
    G.pathAt (precompose M γ k m e) f g R x = delta k ≫ G.pathAt γ f g R x := by
  rw [pathAt, point, Term.eval_pre]
  rfl

theorem liftAt_pre :
    G.liftAt (precompose M γ k m e) f g R t = (G.liftAt γ f g R t).reindex m := by
  rw [liftAt, Term.eval_pre]
  rfl

end Diagram
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

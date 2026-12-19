import SquareKit.Internal.Cubical.SmoothFiberAction
import SquareKit.Internal.Cubical.SmoothCongValues

/-! Keep the path argument of the decoder together with the lifted line.
Its two projections will type application at a crisp variable. -/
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
    {P Q : Ordinary.{l+1}} {p : P ⟶ δ K} {q : Q ⟶ δ K}
    {s : K ⟶ T.codes} {a : Q ⟶ T.total} {h : IsPullback a q T.family (delta s)}
    (Y : Fiber Z h) {f g : P ⟶ Q} (hf : f ≫ q = p) (hg : g ≫ q = p) (U : Line P Q)

structure Lift where
  line : Line (Flat.space p) (Flat.space q)
  above : line.Above (display q) (Line.const (display p))
  start : line.atEnd false = mapped hf
  finish : line.atEnd true = mapped hg
  path : δ (P.obj here) ⟶ paths Y.t Y.ends
  first : path ≫ proj Y.t Y.ends ≫ delta (Y.q.app here) = raw.map f
  second : path ≫ proj Y.t Y.ends ≫ delta (Y.l.app here) = raw.map g
  reads : ((Vertical.eval path).post Y.j).post Y.l = U.reindex (Flat.eval P)
  branch : line.reindex (Flat.box p) = (Y.boxed path).post (Flat.change Y.first)

theorem of_action {W : Line (Flat.space p) (Flat.space q)}
    (o : W.Above (display q) (Line.const (display p)))
    (l : W.atEnd false = mapped hf) (r : W.atEnd true = mapped hg)
    (e : U.atEnd true = g) (b : Y.ActsAt p f U W) :
    ∃ R : Lift Y hf hg U, R.line = W := by
  obtain ⟨V, z, c, d, _, i, j, k⟩ := b
  refine ⟨⟨W, o, l, r, z, ?_, ?_, (congrArg (Line.post · Y.l) j).trans c, k⟩, rfl⟩
  · rw [← Category.assoc, i]
    exact (raw.map_comp _ _).symm.trans (congrArg raw.map (Line.Above.atEnd d true))
  · have t : V.atEnd true ≫ Y.l = Flat.eval P ≫ U.atEnd true :=
      congrArg (fun D => Line.atEnd D true) c
    rw [← Category.assoc, i]
    refine (raw.map_comp (V.atEnd true) Y.l).symm.trans ?_
    erw [t, e, raw.map_comp, raw_eval_id, Category.id_comp]

namespace Diagram
variable (G : Diagram Z M) (f g : A ⟶ B) (U : Line (M.obj A).left (M.obj B).left)

abbrev Homotopy := Lift (G.fiber B) (Over.w (M.map f)) (Over.w (M.map g)) U

theorem homotopy (o : U.Above (M.obj B).hom (Line.const (M.obj A).hom))
    (l : U.atEnd false = (M.map f).left) (r : U.atEnd true = (M.map g).left) :
    Nonempty (G.Homotopy f g U) := by
  obtain ⟨W, a, b, c, d⟩ := (G.fiber B).lift_line (Over.w (M.map f)) (Over.w (M.map g)) U o l r
  obtain ⟨R, _⟩ := of_action (G.fiber B) (Over.w (M.map f)) (Over.w (M.map g)) U a b c r d
  exact ⟨R⟩

end Diagram
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

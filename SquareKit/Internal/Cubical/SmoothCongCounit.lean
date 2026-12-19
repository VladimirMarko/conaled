import SquareKit.Internal.Cubical.SmoothCongComputation
import SquareKit.Internal.Cubical.SmoothFiberCounit

/-! Apply the chosen counit at a typed argument and compute on
a weakened box using the very same induction branch. -/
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

structure CounitAt (U : Counit Z) {Y : Ordinary.{l+1}} {p : Y ⟶ δ K}
    {s : K ⟶ T.codes} {f : Y ⟶ T.total} {h : IsPullback f p T.family (delta s)}
    (R : Fiber Z h) where
  line : Line (space (proj R.t R.ends)) (paths R.t R.ends)
  above : line.Above (proj R.t R.ends) (Line.const (Flat.source R.t R.ends))
  start : line.atEnd false = R.U.decode ≫ R.points.path R.ends
  finish : line.atEnd true = R.pathsAt.read
  restrict : line.post (pathMap R.right.w R.atEnd) =
    U.line.reindex (onSource R.right R.atEnd R.M.over N.marked.over)
  branch : R.CounitBranch U line

theorem Diagram.counit_at (U : Counit Z) (A : C) : Nonempty (CounitAt U (G.fiber A)) := by
  obtain ⟨l, o, e, f, k, ⟨b⟩⟩ := (G.fiber A).counit U
  exact ⟨⟨l, o, e, f, k, b⟩⟩

namespace Arg
variable {U : Counit Z} (R : CounitAt U (G.fiber A)) (t : Arg Γ I A .ordinary)

def counit := R.line.reindex (t.eval G γ w)

theorem counit_laws (o : Valid G γ w P) :
    (t.counit G γ w R).Above (G.base A .crisp) (Line.const (ρ ≫ delta (G.pair γ (t.endAt P)))) ∧
    (t.counit G γ w R).atEnd false = t.decode G γ w ≫ (G.fiber A).points.path (G.fiber A).ends ∧
    (t.counit G γ w R).atEnd true = t.eval G γ w ≫ (G.fiber A).pathsAt.read := by
  refine ⟨?_, congrArg (t.eval G γ w ≫ ·) R.start, congrArg (t.eval G γ w ≫ ·) R.finish⟩
  intro Y j x k
  exact (R.above (atLabel (t.eval G γ w) x) k).trans
    (congrArg (fun m => atLabel m x) (t.typed G γ w P o))

theorem counit_restrict :
    let Y := G.fiber A
    (t.counit G γ w R).post (pathMap Y.right.w Y.atEnd) =
      U.line.reindex (t.eval G γ w ≫ onSource Y.right Y.atEnd Y.M.over N.marked.over) :=
  congrArg (fun H => Line.reindex H (t.eval G γ w)) R.restrict

theorem counit_box (x : Arg Γ I A .crisp) :
    let Y := G.fiber A
    let d := Crisp.AtType.on_leaf (i := Flat.box (proj Y.t Y.ends)) Y.counit_along
    x.box.counit G γ w R =
      (d.line R.branch.term.value).reindex (ρ ≫ raw.map (x.eval G γ w)) :=
  congrArg (fun H => Line.reindex H (ρ ≫ raw.map (x.eval G γ w))) R.branch.result.symm

theorem counit_subst (S : CounitAt U (B₀.fiber (F.obj A))) :
    (t.subst a).counit B₀ η v S =
      t.counit (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) S := by
  rw [counit, eval_subst]
  rfl

theorem counit_pre {O : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ O}
    (k : O ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    t.counit G (precompose M γ k m e) (w.pre G π k m) R = (t.counit G γ w R).reindex m := by
  rw [counit, eval_pre]
  rfl

end Arg
namespace Diagram
variable {U : Counit Z} (R : CounitAt U (G.fiber A)) (x : Term Γ A .crisp .atom)

abbrev counitLeaf := Crisp.AtType.on_leaf (i := Flat.box (proj (G.fiber A).t (G.fiber A).ends))
  (G.fiber A).counit_along

def counitSquare :=
  ((G.counitLeaf (A := A)).line R.branch.term.beta.traceMap).reindex (cylinderMap (G.argument γ x))

theorem counit_refl :
    (G.counitSquare γ R x).reindex (Vertical.insert _ false) =
      (Arg.refl (I := I) x).box.counit G γ w R ∧
    (G.counitSquare γ R x).reindex (Vertical.insert _ true) =
      (G.fiber A).datumLine.reindex (G.argument γ x) := by
  let d := G.counitLeaf (A := A)
  have b : d.line (R.branch.term.beta.atEnd false) =
      (d.line R.branch.term.value).reindex (delta (G.fiber A).M.reflIndex) := by
    exact (congrArg d.line R.branch.term.start).trans (d.line_pre _ _)
  have e : d.line (R.branch.term.beta.atEnd true) = (G.fiber A).datumLine :=
    (congrArg d.line R.branch.term.finish).trans R.branch.read
  rw [Arg.counit_box]
  exact ⟨congrArg (fun S => Line.reindex S (G.argument γ x))
    ((d.line_pre R.branch.term.beta.traceMap (Vertical.insert _ false)).symm.trans b), congrArg (fun S => Line.reindex S (G.argument γ x))
    ((d.line_pre R.branch.term.beta.traceMap (Vertical.insert _ true)).symm.trans e)⟩

theorem counitSquare_subst (r : Assignment Γ Δ F) (S : CounitAt U (B₀.fiber (F.obj A))) :
    B₀.counitSquare η S (x.subst r) =
      (B₀.pre F).counitSquare (Mapped.act r M' B₀.ops η) S x := by
  simp only [counitSquare, argument, point, Term.eval_subst]
  rfl

theorem counitSquare_pre {O : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ O}
    (k : O ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    G.counitSquare (precompose M γ k m e) R x =
      (G.counitSquare γ R x).reindex (cylinderMap m) := by
  rw [counitSquare, argument_pre G γ x k m e]
  rfl

end Diagram
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

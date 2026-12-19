import Examples.SmoothCongNatural
import SquareKit.Internal.Cubical.SmoothCongGraph

/-! Fix one generic proof at A and B. Supply a word and ordinary
argument together, then read its branch and composition square on a box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongGraph
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling Vertical
  Flat.Source Flat.Source.Mapped Cong SmoothMapTerm SmoothCongTerm SmoothCongNatural

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} {T : Crisp.FlatCodes.{u+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Crisp.Syntax.PathCode.Leaf H}
    {M : Paths Node ⥤ Over (δ K)} (G : Diagram Z M) (γ : Valuation Point M σ ρ)
    (w : Inputs Input G ρ) (o : Valid G γ w ends)



theorem before_word :
    ∃ V : G.Generic A B, ∀ f : A ⟶ B, Nonempty (G.AtWord f V) := by
  obtain ⟨V⟩ := G.generic A B
  exact ⟨V, fun f => G.at_word f V⟩

variable (V : G.Generic A B) (U : G.AtWord expanded V)

include o in
theorem moved :
    let t := free.subst move
    let L₀ := t.atGraph G γ w expanded U
    L₀.Above (Flat.target (G.fiber B).t (G.fiber B).ends)
      (Line.const (ρ ≫ delta (G.pair γ ((t.map expanded).endAt ends)))) ∧
    L₀.atEnd false = t.decode G γ w ≫ (G.action expanded).decoded ∧
    L₀.atEnd true = (t.map expanded).decode G γ w ∧
    L₀.post U.output = V.proof.run.line.reindex (t.eval G γ w ≫ U.input) ∧
    L₀ = free.atGraph (G.pre (Paths.lift expand)) (act movePoints M G.ops γ) (move.act G γ w) f U := by
  intro t L₀
  obtain ⟨x, y⟩ := t.atGraph_ends G γ w expanded U
  exact ⟨t.atGraph_above G γ w expanded U o, x, y, t.atGraph_restrict G γ w expanded U,
    Arg.atGraph_subst move G γ w f free U⟩

theorem boxed :
    (path.box.atGraph G γ w expanded U).post U.output =
      V.proof.run.branch.line.reindex (ρ ≫ Flat.raw.map (path.eval G γ w) ≫
        delta ((pathMap U.source.right.w U.source.ends).app here)) ∧
    U.result.Parameters ∧
    U.result.datum.square.post U.output =
      V.proof.datum.square.reindex (cylinderMap (delta (U.argument.x.app here))) :=
  ⟨Arg.atGraph_box G γ w expanded U path, U.result.parameters, U.square⟩

theorem changed {J : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    {π : Y ⟶ δ J} (l : J ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta l) :
    free.atGraph G (precompose M γ l m e) (w.pre G π l m) expanded U =
      (free.atGraph G γ w expanded U).reindex m :=
  Arg.atGraph_pre G γ w expanded U free l m e

end Examples.SmoothCongGraph

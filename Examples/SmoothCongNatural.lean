import Examples.SmoothCongTerm
import SquareKit.Internal.Cubical.SmoothCongComputation

/-! Read naturality before and after changing both the argument and
the function. Keep the original composition and computation squares. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongNatural
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
  Flat.Source Flat.Source.Mapped Cong SmoothMapTerm SmoothCongTerm

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} {T : Crisp.FlatCodes.{u+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Crisp.Syntax.PathCode.Leaf H}
    {M : Paths Node ⥤ Over (δ K)} (G : Diagram Z M) (γ : Valuation Point M σ ρ)
    (w : Inputs Input G ρ) (o : Valid G γ w ends)


abbrev expanded := (Paths.lift expand).map f

include o in
theorem moved :
    ∃ R : G.Proof expanded,
      let t := free.subst move
      let line := t.natural G γ w expanded R
      line.Above (Flat.target (G.fiber B).t (G.fiber B).ends)
        (Line.const (ρ ≫ delta (G.pair γ (fun j => ((point j).apply h).apply (h ≫ f))))) ∧
      line.atEnd false = t.decode G γ w ≫ (G.action expanded).decoded ∧
      line.atEnd true = (t.map expanded).decode G γ w ∧
      line = free.natural (G.pre (Paths.lift expand)) (act movePoints M G.ops γ) (move.act G γ w) f R := by
  obtain ⟨R⟩ := G.proof expanded
  have b : ((free.subst move).natural G γ w expanded R).Above
      (Flat.target (G.fiber B).t (G.fiber B).ends)
      (Line.const (ρ ≫ delta (G.pair γ (((free.subst move).map expanded).endAt ends)))) :=
    (free.subst move).above G γ w expanded R o
  have a : ((free.subst move).map expanded).endAt ends =
      fun j => ((point j).apply h).apply (h ≫ f) := funext twice
  rw [a] at b
  obtain ⟨j, k⟩ := (free.subst move).endpoints G γ w expanded R
  exact ⟨R, @b, j, k, Arg.natural_subst move G γ w f free R⟩

theorem supplied (R : G.Proof ((Paths.lift shrink).map f)) :
    free.natural (G.pre (Paths.lift shrink)) (act keep M G.ops γ) (supply.act G γ w) f R =
      R.run.branch.line.reindex (ρ ≫ Flat.raw.map (path.eval G γ w)) :=
  (Arg.natural_subst supply G γ w f free R).symm.trans (Arg.on_box G γ w _ R path)

theorem pasted (R : G.Proof ((Paths.lift shrink).map expanded)) :
    ((free.subst move).subst supply).natural G γ w ((Paths.lift shrink).map expanded) R =
      free.natural (G.pre (Paths.lift expand ⋙ Paths.lift shrink))
        (act (Mapped.paste movePoints keep) M G.ops γ) ((move.paste supply).act G γ w) f R := by
  rw [Arg.paste]
  exact Arg.natural_subst (move.paste supply) G γ w f free R

theorem diagonal_edges (R : G.Proof f) :
    let x := point false
    (G.computation γ f R x).reindex (Vertical.insert _ false) =
      ((free.subst supply).subst diagonal).natural G γ w f R ∧
    (G.computation γ f R x).reindex (Vertical.insert _ true) =
      (G.composition γ f R x).reindex (Vertical.insert _ false) ∧
    (G.composition γ f R x).atEnd false =
      (((G.fiber A).H.post (G.action f).decoded).reindex (G.argument γ x)).traceMap ∧
    (G.composition γ f R x).atEnd true =
      ((G.fiber B).H.reindex (G.argument γ x ≫ delta ((M.map f).left.app here))).traceMap := by
  intro x
  obtain ⟨a, b⟩ := G.at_refl γ w f R x
  exact ⟨a, b, G.composition_edges γ f R x⟩

theorem squares (R : G.Proof expanded) (j : Bool) :
    let D := G.pre (Paths.lift expand)
    let η := act movePoints M G.ops γ
    G.computation γ expanded R ((point j).apply h) = D.computation η f R (point j) ∧
    G.composition γ expanded R ((point j).apply h) = D.composition η f R (point j) :=
  Diagram.squares_subst G γ f (point j) movePoints R

theorem restrict (R : G.Proof f) {U : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    {π : Y ⟶ δ U} (l : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta l) :
    let η := precompose M γ l m e
    let x := point false
    free.natural G η (w.pre G π l m) f R = (free.natural G γ w f R).reindex m ∧
    G.computation η f R x = (G.computation γ f R x).reindex (cylinderMap m) ∧
    G.composition η f R x = (G.composition γ f R x).reindex (cylinderMap m) :=
  ⟨Arg.natural_pre G γ w f R free l m e, G.squares_pre γ f R _ l m e⟩

end Examples.SmoothCongNatural

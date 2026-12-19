import Examples.SmoothCongTerm
import SquareKit.Internal.Cubical.SmoothCongRecovery

/-! Apply counit and the left recovery of the same represented comparison.
Then substitute a mapped input, a box, and boxed reflexivity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongCounit
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling Vertical
  Flat.Source Flat.Source.Mapped Cong SmoothMapTerm SmoothCongTerm Crisp.Syntax.PathCode

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} {T : Crisp.FlatCodes.{u+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : Paths Node ⥤ Over (δ K)} (G : Diagram Z M) (γ : Valuation Point M σ ρ)
    (w : Inputs Input G ρ) (o : Valid G γ w ends) (O : OrdinaryRecovery H)

theorem choices :
    let Y := G.fiber A
    ∃ B : O.Boxes Z, Nonempty (B.AtFiber Y) ∧ ∃ U : Counit Z, Nonempty (CounitAt U Y) := by
  intro Y
  obtain ⟨B⟩ := O.boxes Z
  obtain ⟨S⟩ := B.at_fiber Y
  obtain ⟨U⟩ := Z.counit
  exact ⟨B, ⟨S⟩, U, G.counit_at U A⟩

variable {O} {B : O.Boxes Z} (S : B.AtFiber (G.fiber A)) {U : Counit Z} (R : CounitAt U (G.fiber A))

example := G.internal S

include o in
theorem together :
    (free.recover G γ w S).Above (G.base A .ordinary) (Line.const (ρ ≫ delta (G.pair γ (free.endAt ends)))) ∧
    (free.recover G γ w S).atEnd false = free.decode G γ w ≫ (G.fiber A).U.laws.inv ∧
    (free.recover G γ w S).atEnd true = free.eval G γ w ∧
    (free.counit G γ w R).Above (G.base A .crisp) (Line.const (ρ ≫ delta (G.pair γ (free.endAt ends)))) ∧
    (free.counit G γ w R).atEnd false = free.decode G γ w ≫ (G.fiber A).points.path (G.fiber A).ends ∧
    (free.counit G γ w R).atEnd true = free.eval G γ w ≫ (G.fiber A).pathsAt.read := by
  obtain ⟨l, x, y⟩ := free.recover_laws G γ w S o
  exact ⟨@l, x, y, free.counit_laws G γ w R o⟩

theorem moved :
    let D := G.pre (Paths.lift expand)
    let η := act movePoints M G.ops γ
    let v := move.act G γ w
    (free.subst move).counit G γ w R = free.counit D η v R ∧
    (free.subst move).recover G γ w S = free.recover D η v S ∧
    G.counitSquare γ R ((point false).apply h) = D.counitSquare η R (point false) :=
  ⟨Arg.counit_subst move G γ w free R, Arg.recover_subst move G γ w free S,
    Diagram.counitSquare_subst G γ (point false) movePoints R⟩

theorem branch :
    let Y := G.fiber A
    ((free.subst supply).counit G γ w R).post (pathMap Y.right.w Y.atEnd) =
      U.line.reindex (path.box.eval G γ w ≫ Flat.onSource Y.right Y.atEnd Y.M.over N.marked.over) ∧
    (free.subst supply).counit G γ w R =
      ((G.counitLeaf (A := A)).line R.branch.term.value).reindex (ρ ≫ Flat.raw.map (path.eval G γ w)) ∧
    (G.counitSquare γ R (point false)).reindex (Vertical.insert _ false) =
      ((free.subst supply).subst diagonal).counit G γ w R ∧
    (G.counitSquare γ R (point false)).reindex (Vertical.insert _ true) =
      Y.datumLine.reindex (G.argument γ (point false)) :=
  ⟨path.box.counit_restrict G γ w R, Arg.counit_box G γ w R path, G.counit_refl γ w R (point false)⟩

theorem change {J : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    {π : Y ⟶ δ J} (k : J ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    let η := precompose M γ k m e
    free.counit G η (w.pre G π k m) R = (free.counit G γ w R).reindex m ∧
    free.recover G η (w.pre G π k m) S = (free.recover G γ w S).reindex m ∧
    G.counitSquare η R (point false) = (G.counitSquare γ R (point false)).reindex (cylinderMap m) :=
  ⟨free.counit_pre G γ w R k m e, free.recover_pre G γ w S k m e,
    G.counitSquare_pre γ R (point false) k m e⟩

end Examples.SmoothCongCounit

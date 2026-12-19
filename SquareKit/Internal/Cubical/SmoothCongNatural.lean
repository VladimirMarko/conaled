import SquareKit.Internal.Cubical.SmoothCongSubstitution

/-! Interpret comparison-natural at a typed ordinary argument. Use
one specified naturality induction on both sides of substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Crisp.Syntax.PathCode
universe u v w l
variable {C D : Type v} [Category.{w} C] [Category.{w} D]
    {Γ : C → Variables.{u}} {Δ : D → Variables.{u}} {I : Slots.{u} C} {J : Slots.{u} D}
    {A B : C} {i : Zone} {F : C ⥤ D}
    {K L : Presheaf.Context.{l+1}} {X : Ordinary.{l+1}} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {T : Crisp.FlatCodes.{l+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Leaf H}
    {M : C ⥤ Over (δ K)}
    (G : Diagram Z M) (γ : Valuation Γ M σ ρ) (w : Inputs I G ρ)
    {P : Ends Γ I} {Q : Ends Δ J} {r : Assignment Γ Δ F} (a : Sub P Q r)
    {M' : D ⥤ Over (δ K)} (B₀ : Diagram Z M')
    (η : Valuation Δ M' σ ρ) (v : Inputs J B₀ ρ) (f : A ⟶ B)

abbrev Diagram.Proof := Fiber.Naturality (G.fiber A) (G.fiber B) (M.map f).left

theorem Diagram.proof : Nonempty (G.Proof f) :=
  Fiber.naturality (Over.w (M.map f)) _ _

variable (R : G.Proof f)

theorem Diagram.maps :
    R.run.line.atEnd false = (G.fiber A).U.decode ≫ (G.action f).decoded ∧
    R.run.line.atEnd true = (G.action f).boxed ≫ (G.fiber B).U.decode := by
  rw [Subsingleton.elim (G.action f) R.toMap]
  exact ⟨R.run.start, R.run.finish⟩

namespace Arg
variable (t : Arg Γ I A .ordinary)

abbrev decode := t.eval G γ w ≫ (G.fiber A).U.decode
def natural := R.run.line.reindex (t.eval G γ w)

theorem endpoints :
    (t.natural G γ w f R).atEnd false = t.decode G γ w ≫ (G.action f).decoded ∧
    (t.natural G γ w f R).atEnd true = (t.map f).decode G γ w := by
  obtain ⟨l, b⟩ := G.maps f R
  exact ⟨congrArg (t.eval G γ w ≫ ·) l, congrArg (t.eval G γ w ≫ ·) b⟩

theorem above_at (o : Valid G γ w P)
    {S : Line (G.carrier A .ordinary)
      (paths (display (G.fiber B).t) (introEnds (G.fiber B).t (G.fiber B).ends))}
    {p : G.carrier A .ordinary ⟶ δ ((G.fiber B).B.obj here)}
    (h : S.Above (Flat.target (G.fiber B).t (G.fiber B).ends) (Line.const p))
    (e : (S.reindex (t.eval G γ w)).atEnd true = (t.map f).decode G γ w) :
    (S.reindex (t.eval G γ w)).Above (Flat.target (G.fiber B).t (G.fiber B).ends)
      (Line.const (ρ ≫ delta (G.pair γ ((t.map f).endAt P)))) := by
  have u : (t.map f).decode G γ w ≫ Flat.target (G.fiber B).t (G.fiber B).ends =
      ρ ≫ delta (G.pair γ ((t.map f).endAt P)) := by
    erw [decode, Category.assoc, (G.fiber B).U.laws.over]
    exact (t.map f).typed G γ w P o
  erw [← u, ← e]
  intro V j x k
  exact (h (atLabel (t.eval G γ w) x) k).trans
    (congrArg (fun h => atLabel h (atLabel (t.eval G γ w) x)) (Line.Above.atEnd h true).symm)

theorem above (o : Valid G γ w P) :
    (t.natural G γ w f R).Above (Flat.target (G.fiber B).t (G.fiber B).ends)
      (Line.const (ρ ≫ delta (G.pair γ ((t.map f).endAt P)))) :=
  t.above_at G γ w f o R.run.above (t.endpoints G γ w f R).2

theorem on_box (x : Arg Γ I A .crisp) :
    x.box.natural G γ w f R =
      R.run.branch.line.reindex (ρ ≫ raw.map (x.eval G γ w)) :=
  congrArg (fun L => Line.reindex L (ρ ≫ raw.map (x.eval G γ w))) R.run.restrict

theorem natural_subst (S : B₀.Proof (F.map f)) :
    (t.subst a).natural B₀ η v (F.map f) S =
      t.natural (B₀.pre F) (Mapped.act r M' B₀.ops η) (a.act B₀ η v) f S := by
  rw [natural, eval_subst]
  rfl

theorem natural_pre {U : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U}
    (k : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    t.natural G (precompose M γ k m e) (w.pre G π k m) f R =
      (t.natural G γ w f R).reindex m := by
  rw [natural, eval_pre]
  rfl

end Arg
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

import Examples.SmoothMapTerm
import SquareKit.Internal.Cubical.SmoothHomotopyApplication

/-! Compare parallel words on a free ordinary input and read the
argument of the decoder at a crisp point moved by the loop. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongHomotopy
open CategoryTheory SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling Vertical
  Flat.Source Flat.Source.Mapped Cong SmoothMapTerm

universe u
variable {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    {σ : L ⟶ K} {ρ : X ⟶ δ L} {T : Crisp.FlatCodes.{u+1}} {N : Crisp.Syntax.PathCode T}
    {E : N.InductionAt} {H : N.Decoder E} {Z : Crisp.Syntax.PathCode.Leaf H}
    {M : Paths Node ⥤ Over (δ K)} (G : Diagram Z M) (γ : Valuation Slot M σ ρ)
    {U : Line (M.obj A).left (M.obj B).left}

abbrev other := h ≫ f

theorem free (o : U.Above (M.obj B).hom (Line.const (M.obj A).hom))
    (l : U.atEnd false = (M.map f).left) (r : U.atEnd true = (M.map other).left) :
    ∃ R : G.Homotopy f other U,
      (G.liftAt γ f other R x).Above (Flat.display (M.obj B).hom) (Line.const (ρ ≫ delta σ)) ∧
      (G.liftAt γ f other R x).atEnd false = ((x.map f).eval M G.ops γ).val ∧
      (G.liftAt γ f other R x).atEnd true = ((x.map other).eval M G.ops γ).val := by
  obtain ⟨R⟩ := G.homotopy f other U o l r
  exact ⟨R, G.liftAt_laws γ f other R x⟩

variable (R : G.Homotopy f other U)

theorem box :
    let t := y.apply h
    let z := G.pathAt γ f other R t
    z ≫ G.base B .crisp = delta (G.pair γ (fun j => t.apply (if j then other else f))) ∧
    ((Vertical.eval z).post (G.fiber B).j).post (G.fiber B).l = U.reindex (t.eval M G.ops γ).val ∧
    G.liftAt γ f other R t.box.weaken =
      (((G.fiber B).boxed z).post (Flat.change (G.fiber B).first)).reindex ρ :=
  ⟨G.pathAt_over γ f other R _, G.pathAt_reads γ f other R _, G.liftAt_box γ f other R _⟩

abbrev F := Paths.lift expand

theorem replace (S : G.Homotopy (F.map f) (F.map other) U) :
    G.liftAt γ (F.map f) (F.map other) S (x.subst first) =
      (G.pre F).liftAt (act first M G.ops γ) f other S x ∧
    G.pathAt γ (F.map f) (F.map other) S ((y.apply h).subst first) =
      (G.pre F).pathAt (act first M G.ops γ) f other S (y.apply h) :=
  ⟨Diagram.liftAt_subst f other x first G γ S, Diagram.pathAt_subst f other (y.apply h) first G γ S⟩

theorem change {J : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    {π : Y ⟶ δ J} (k : J ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    G.liftAt (precompose M γ k m e) f other R x = (G.liftAt γ f other R x).reindex m ∧
    G.pathAt (precompose M γ k m e) f other R y = delta k ≫ G.pathAt γ f other R y :=
  ⟨G.liftAt_pre γ f other R x k m e, G.pathAt_pre γ f other R y k m e⟩

end Examples.SmoothCongHomotopy

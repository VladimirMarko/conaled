import SquareKit.Internal.Cubical.SmoothCongNatural

/-! Read the whole computation square at a supplied point. Its final
edge is the path of the specified composition square. -/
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

namespace Diagram
variable (R : G.Proof f)

abbrev onLeaf := Crisp.AtType.on_leaf (i := Flat.box (proj (G.fiber A).t (G.fiber A).ends))
  ((G.fiber A).U.natural_along R.v R.e (G.fiber B).U)

abbrev beta := (G.onLeaf f R).line R.run.branch.term.beta.traceMap

theorem beta_edges :
    (G.beta f R).reindex (Vertical.insert _ false) =
      R.run.branch.line.reindex (delta (G.fiber A).M.reflIndex) ∧
    (G.beta f R).reindex (Vertical.insert _ true) = R.datum.path := by
  have h := R.run.branch.compute
  exact ⟨((G.onLeaf f R).line_pre _ _).symm.trans h.1,
    ((G.onLeaf f R).line_pre _ _).symm.trans h.2⟩

variable (x : Term Γ A .crisp .atom)
abbrev argument := ρ ≫ delta (G.point γ x)

def computation := (G.beta f R).reindex (cylinderMap (G.argument γ x))
def composition := R.datum.square.reindex (cylinderMap (G.argument γ x))

theorem at_refl :
    (G.computation γ f R x).reindex (Vertical.insert _ false) =
      (Arg.refl (I := I) x).box.natural G γ w f R ∧
    (G.computation γ f R x).reindex (Vertical.insert _ true) =
      (G.composition γ f R x).reindex (Vertical.insert _ false) := by
  rw [Arg.on_box]
  have h := G.beta_edges f R
  exact ⟨congrArg (fun S => Line.reindex S (G.argument γ x)) h.1,
    congrArg (fun S => Line.reindex S (G.argument γ x)) h.2⟩

theorem composition_edges :
    (G.composition γ f R x).atEnd false =
      (((G.fiber A).H.post (G.action f).decoded).reindex (G.argument γ x)).traceMap ∧
    (G.composition γ f R x).atEnd true =
      ((G.fiber B).H.reindex (G.argument γ x ≫ delta ((M.map f).left.app here))).traceMap := by
  rw [Subsingleton.elim (G.action f) R.toMap]
  have u (L : Line (δ ((M.obj A).left.obj here))
      (paths (display (G.fiber B).t) (introEnds (G.fiber B).t (G.fiber B).ends))) :
      L.reverse.reverse = L :=
    Line.ext fun z t => congrArg (L.val z) (Chain.reverse_reverse t)
  exact ⟨congrArg (cylinderMap (G.argument γ x) ≫ ·) R.datum.left,
    (congrArg (cylinderMap (G.argument γ x) ≫ ·) R.datum.right).trans
      (congrArg (fun L => (Line.reindex L (G.argument γ x)).traceMap)
        (u _))⟩

theorem argument_pre {U : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U}
    (k : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    G.argument (precompose M γ k m e) x = m ≫ G.argument γ x := by
  have h : G.point (precompose M γ k m e) x = k ≫ G.point γ x :=
    NatTrans.congr_app (x.eval_pre M G.ops γ k m e) here
  rw [argument, h, argument, ← Category.assoc m, e]
  rfl

theorem squares_pre {U : Presheaf.Context.{l+1}} {Y : Ordinary.{l+1}} {π : Y ⟶ δ U}
    (k : U ⟶ L) (m : Y ⟶ X) (e : m ≫ ρ = π ≫ delta k) :
    let ζ := precompose M γ k m e
    G.computation ζ f R x = (G.computation γ f R x).reindex (cylinderMap m) ∧
    G.composition ζ f R x = (G.composition γ f R x).reindex (cylinderMap m) := by
  intro ζ
  have h : G.argument ζ x = m ≫ G.argument γ x := argument_pre G γ x k m e
  rw [computation, composition, h]
  exact ⟨rfl, rfl⟩

theorem squares_subst (r : Assignment Γ Δ F) (S : B₀.Proof (F.map f)) :
    B₀.computation η (F.map f) S (x.subst r) =
      (B₀.pre F).computation (Mapped.act r M' B₀.ops η) f S x ∧
    B₀.composition η (F.map f) S (x.subst r) =
      (B₀.pre F).composition (Mapped.act r M' B₀.ops η) f S x := by
  simp only [computation, composition, argument, point, Term.eval_subst]
  exact ⟨rfl, rfl⟩

end Diagram
end SquareKit.Cubical.SmoothModes.Flat.Source.Mapped.Cong

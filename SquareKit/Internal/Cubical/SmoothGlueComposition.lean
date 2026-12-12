import SquareKit.Internal.Cubical.SmoothGlueWall
import SquareKit.Internal.Cubical.SmoothGlueExtension

/-! Compose in Glue and recover the prescribed composition on its face. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W T A P Q B : Ordinary.{u}} {θ : Extent W} {a : A ⟶ W}
    {t : T ⟶ θ.part} {e : T ⟶ A} {φ : Extent P} {L : Line P W}
    {X : Siteᵒᵖ} {I : Cubeᵒᵖ}

namespace Box
variable {u : B ⟶ A} (b : Box (u ≫ a) L φ)

def far : φ.part ⟶ B := transformation (P := φ.part) (W := B)
  (fun x => b.tube x.val x.property (Cube.endpoint _ true)) (by
    intro X Y I J x f k
    erw [φ.part_move]
    have e := b.natural x.val x.property (Cube.endpoint _ true) f k (φ.act x f k).property
    rw [Cube.comp_endpoint] at e
    exact e)

variable {F : Composition a} (hF : F.Lawful)
def farFiber (hF : F.Lawful) : PartialFiber a u φ where
  b := F.comp L φ b.first
  y := b.far
  path := Line.const (b.far ≫ u)
  above := by
    intro X I x j
    exact (b.over x.val x.property (Cube.endpoint _ true)).trans
      (congrArg (fun m => atLabel m x.val) (hF.over _ _ b.first)).symm
  start := rfl
  finish := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (hF.full _ _ b.first x.val x.property).symm

variable {U : FiberExtension a u (Extent.top W)} (hU : U.Lawful)
def corrected (hF : F.Lawful) (U : FiberExtension a u (Extent.top W)) :=
  U.lift (b.farFiber hF) (fun _ => rfl)

include hU hF

theorem corrected_over : b.corrected hF U ≫ u ≫ a = L.atEnd true := by
  let d := b.farFiber hF
  rw [← Category.assoc]
  exact (congrArg (· ≫ a) (hU.start d (fun _ => rfl)).symm).trans
    ((Line.Above.atEnd (hU.above d (fun _ => rfl)) false).trans (hF.over _ _ b.first))

theorem corrected_full (x : Value P X I) (h : Face.Full (φ.val x)) :
    atLabel (b.corrected hF U) x = b.tube x h (Cube.endpoint _ true) :=
  congrArg (fun m : φ.part ⟶ B => atLabel m (X := X) (I := I) ⟨x, h⟩)
    (hU.lift_face (b.farFiber hF) (fun _ => rfl))

theorem corrected_pre (σ : Q ⟶ P) : σ ≫ b.corrected hF U = (b.reindex σ).corrected hF U := by
  have e : (b.farFiber hF).pre σ = (b.reindex σ).farFiber hF := by
    unfold farFiber PartialFiber.pre
    congr 1
    exact hF.uniform _ _ b.first σ
  unfold corrected
  erw [hU.lift_pre, e]

omit hU in
theorem corrected_congr {ψ : Extent P} (c : Box (u ≫ a) L ψ) (h : φ = ψ)
    (cap : b.cap = c.cap)
    (tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (hx hy j), b.tube x hx j = c.tube x hy j) :
    b.corrected hF U = c.corrected hF U := by
  subst ψ
  rw [Box.ext b cap (fun x hx j => tube x hx hx j)]
end Box

namespace Glue
variable (g : Glue θ a t e) {E : FiberExtension a e θ} (hE : E.Lawful)
    {F : Composition a} (hF : F.Lawful) {G : Composition t} (hG : G.Lawful)

def compose (hE : E.Lawful) (hF : F.Lawful) (hG : G.Lawful) : Composition g.proj where
  comp _ _ b := (g.expand b hG).corrected hF (g.unglueExtension hE hF)

theorem compose_lawful : (g.compose hE hF hG).Lawful where
  over _ _ b := (g.expand b hG).corrected_over hF (g.unglueExtension_lawful hE hF)
  full {_} _ _ b {_ _} x h :=
    ((g.expand b hG).corrected_full hF (g.unglueExtension_lawful hE hF) x
      ((Face.full_join _ _).mpr (.inl h))).trans (g.tube_left (G := G) b x ((Face.full_join _ _).mpr (.inl h)) _ h)
  uniform L φ b σ := by
    refine ((g.expand b hG).corrected_pre hF (g.unglueExtension_lawful hE hF) σ).trans ?_
    refine Box.corrected_congr _ hF (g.expand (b.reindex σ) hG) ?_ rfl (g.expand_pre b hG σ)
    rw [L.throughout_pre]
    rfl

theorem on_wall (b : Box g.proj L φ) :
    (L.throughout θ).incl ≫ (g.compose hE hF hG).comp L φ b =
      Composition.project g.square (b.reindex (L.throughout θ).incl) (L.inside θ) rfl G := by
  have p : (L.throughout θ).incl ≫ (g.compose hE hF hG).comp L φ b =
      (g.wall b G).atEnd true := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have l : Face.Full ((φ.join (L.throughout θ)).val x.val) :=
      (Face.full_join _ _).mpr (.inr x.property)
    exact ((g.expand b hG).corrected_full hF (g.unglueExtension_lawful hE hF) x.val l).trans
      (g.tube_right b hG x.val l _ x.property)
  exact p.trans (congrArg (· ≫ g.embed) (G.fill_finish (g.inner b) hG))

theorem recover : Composition.pull (g.compose_lawful hE hF hG) g.square = G := by
  apply Composition.ext
  intro P K φ b
  apply (cancel_mono g.embed).1
  rw [Composition.pull_label, ← Composition.project_post g.square K G b]
  let ψ := (K.post θ.incl).throughout θ
  have h : ψ.Full := by
    intro X I x
    exact (Face.allFresh_full _).mpr (K.freshAt x).property
  let s := ψ.into (𝟙 P) h
  have w := g.on_wall hE hF hG (b.post g.square.w)
  have r := Composition.project_reindex g.square (b.post g.square.w) K rfl hG ψ.incl
  exact congrArg (s ≫ ·) (w.trans r.symm)

end Glue
end SquareKit.Cubical.SmoothModes

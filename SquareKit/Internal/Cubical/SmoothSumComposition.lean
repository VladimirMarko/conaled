import SquareKit.Internal.Cubical.SmoothTreeSize
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothFilling

/-! Smallness and composition for a composite display. The first component
is the chosen composition on the first display. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u v
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {A M W P : Ordinary.{u}}
    {p : M ⟶ W} {q : A ⟶ M} {L : Line P W} {φ : Extent P}

theorem SmallFibers.comp (hq : SmallFibers.{u, v} q) (hp : SmallFibers.{u, v} p) :
    SmallFibers.{u, v} (q ≫ p) := by
  intro X I w
  let fiber (m : Value M X I) := {a : Value A X I // atLabel q a = m}
  let B := {m : Value M X I // atLabel p m = w}
  let : Small.{v} B := hp w
  let : ∀ m, Small.{v} (fiber m) := fun m => hq m
  let pack : (Σ m : B, fiber m.val) → {a : Value A X I // atLabel (q ≫ p) a = w} :=
    fun t => ⟨t.2.val, (congrArg (atLabel p) t.2.property).trans t.1.property⟩
  apply small_of_surjective (f := pack)
  exact fun x => ⟨⟨⟨atLabel q x.val, x.property⟩, ⟨x.val, rfl⟩⟩, rfl⟩

namespace Box
variable (b : Box (q ≫ p) L φ) {F : Composition p} (hF : F.Lawful)
def first : Box p L φ := b.post (α := q) (σ := 𝟙 W) (Category.comp_id _).symm

def second (hF : F.Lawful) : Box q (F.fill b.first) φ where
  cap := b.cap
  start := (F.fill_start b.first hF).symm
  tube := b.tube
  over x h r := (F.fill_tube b.first hF x h r).symm
  bottom := b.bottom
  natural := b.natural
end Box

namespace Composition
variable {F : Composition p} (hF : F.Lawful) {G : Composition q} (hG : G.Lawful)

def total (G : Composition q) (hF : F.Lawful) : Composition (q ≫ p) where
  comp _ _ b := G.comp _ _ (b.second hF)

theorem total_fst (hG : G.Lawful) (b : Box (q ≫ p) L φ) :
    (total G hF).comp L φ b ≫ q = F.comp L φ b.first :=
  (hG.over _ _ (b.second hF)).trans (F.fill_finish b.first hF)

theorem total_lawful (hG : G.Lawful) (hF : F.Lawful) : (total G hF).Lawful where
  over L φ b := by rw [← Category.assoc, total_fst hF hG, hF.over]
  full {_} _ _ b {_ _} x h := hG.full _ _ (b.second hF) x h
  uniform L φ b s := by
    unfold total
    dsimp only
    rw [hG.uniform]
    exact G.comp_congr _ (F.fill_uniform b.first hF s) rfl rfl (by intros; rfl)
end Composition

end SquareKit.Cubical.SmoothModes

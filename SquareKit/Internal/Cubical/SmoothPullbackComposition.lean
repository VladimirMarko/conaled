import SquareKit.Internal.Cubical.SmoothFilling

/-! Change the base of a chosen composition along a pullback square. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {A B W V P Q : Ordinary.{u}}
variable {α : A ⟶ B} {π : A ⟶ W} {τ : B ⟶ V} {σ : W ⟶ V}
  {φ : Extent P} {L : Line P W}

def Line.post (L : Line P W) (σ : W ⟶ V) : Line P V where
  val x r := atLabel σ (L.val x r)
  natural x r f k := by rw [← label_move, L.natural]

def Box.post (b : Box π L φ) (e : α ≫ τ = π ≫ σ) :
    Box τ (L.post σ) φ where
  cap := b.cap ≫ α
  start := by rw [Category.assoc, e, ← Category.assoc, b.start]; rfl
  tube x h r := atLabel α (b.tube x h r)
  over x h r := (congrArg (fun a => atLabel a (b.tube x h r)) e).trans
    (congrArg (atLabel σ) (b.over x h r))
  natural x h r f k h' := by rw [← label_move, b.natural _ _ _ _ _ h']
  bottom x h := congrArg (atLabel α) (b.bottom _ _)

namespace Composition
variable {F : Composition τ}

def pull (hF : F.Lawful) (e : IsPullback α π τ σ) : Composition π where
  comp L _ b := e.lift (F.comp _ _ (b.post e.w)) (L.atEnd true) (hF.over _ _ _)

theorem pull_label (hF : F.Lawful) (e : IsPullback α π τ σ) (b : Box π L φ) :
    (pull hF e).comp L φ b ≫ α = F.comp _ _ (b.post e.w) :=
  e.lift_fst _ _ _

theorem pull_base (hF : F.Lawful) (e : IsPullback α π τ σ) (b : Box π L φ) :
    (pull hF e).comp L φ b ≫ π = L.atEnd true :=
  e.lift_snd _ _ _

theorem pull_lawful (hF : F.Lawful) (e : IsPullback α π τ σ) : (pull hF e).Lawful where
  over _ _ _ := pull_base hF e _
  full {_} L φ b {X I} x h := by
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact (congrArg (fun f => atLabel f x) (pull_label hF e b)).trans
        (hF.full _ _ (b.post e.w) x h)
    · exact (congrArg (fun f => atLabel f x) (pull_base hF e b)).trans (b.over _ _ _).symm
  uniform L φ b f := by
    apply e.hom_ext
    · rw [Category.assoc, pull_label, pull_label, hF.uniform]; rfl
    · rw [Category.assoc, pull_base, pull_base]; rfl

theorem ext {G : Composition τ} (eq : ∀ {P : Ordinary.{u}} (L : Line P V) (φ : Extent P) (b : Box τ L φ),
    F.comp L φ b = G.comp L φ b) : F = G := by
  cases F
  cases G
  congr 1
  funext P L φ b
  exact eq L φ b

theorem pull_id (hF : F.Lawful) (e : IsPullback (𝟙 B) τ τ (𝟙 V)) : pull hF e = F := by
  apply ext
  intro P L φ b
  exact (Category.comp_id _).symm.trans (pull_label hF e b)

theorem pull_paste {E D : Ordinary.{u}} {β : E ⟶ A} {ρ : E ⟶ D} {δ : D ⟶ W}
    (hF : F.Lawful) (e : IsPullback α π τ σ) (d : IsPullback β ρ π δ) :
    pull (pull_lawful hF e) d = pull hF (d.paste_horiz e) := by
  apply ext
  intro P L φ b
  apply (d.paste_horiz e).hom_ext
  · rw [← Category.assoc, pull_label, pull_label, pull_label]
    rfl
  · rw [pull_base, pull_base]
end Composition
end SquareKit.Cubical.SmoothModes

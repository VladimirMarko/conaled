import SquareKit.Internal.Cubical.CartesianEquivalenceExtension
import SquareKit.Internal.Cubical.CartesianHomotopyEquivalences

/-! Comparisons of actual fillers retain their common cap and tube. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (φ : Subcontext Γ) (s t : Term A)
    (hs : ∀ x, (φ.reindex (projection (interval Γ))).Holds x → s.val x = t.val x)

def tube : PartialSection (homogeneousPath A s t)
    (φ.reindex (projection (interval Γ))) where
  val x hx := ⟨{
    val := fun {_y} _f _r => s.val _
    naturality := fun _f g _r => s.property g },
    fun f => ⟨rfl, hs _ ((φ.reindex (projection (interval Γ))).natural f hx)⟩⟩
  natural f hx := by
    apply Subtype.ext
    apply PiElement.ext
    intro y g r
    rfl

variable (ρ : Term (interval Γ)) (h : Term.reindex s (graph ρ) = Term.reindex t (graph ρ))

def initial : Term (reindex (homogeneousPath A s t) (graph ρ)) where
  val x := ⟨{
    val := fun {_y} _f _r => s.val _
    naturality := fun _f g _r => s.property g },
    fun f => ⟨rfl, (s.property f).symm.trans
      ((congrArg (fun a => A.map f a) (congrArg (fun q => q.val x) h)).trans (t.property f))⟩⟩
  property f := by
    apply Subtype.ext
    apply PiElement.ext
    intro y g r
    rfl

def box : OpenBox (homogeneousPath A s t) φ ρ where
  tube := tube φ s t hs
  base := initial s t ρ h
  boundary x hx := by
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    rfl

variable (F : Filling A) (hF : F.Lawful)

/-- Compare sections with a common cap, fixing their shared tube. -/
noncomputable def comparison : Term (homogeneousPath A s t) :=
  (pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t).fill (𝟙 _) φ ρ (box φ s t hs ρ h)

theorem comparison_initial :
    Term.reindex (comparison φ s t hs ρ h F hF) (graph ρ) = initial s t ρ h :=
  (pathFilling_fills (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t (𝟙 _) φ ρ (box φ s t hs ρ h)).1

theorem comparison_tube (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Holds x)
    {y : (total (interval Γ)).Elements} (f : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((comparison φ s t hs ρ h F hF).val x).val.val f r = s.val y :=
  congrArg (fun p => p.val.val f r)
    ((pathFilling_fills (F.reindex (projection (interval (total (interval Γ)))))
      (hF.reindex _) s t (𝟙 _) φ ρ (box φ s t hs ρ h)).2 x hx)

/-- Independent lawful fillings of the same open box are compared relative to its boundary. -/
noncomputable def fillers {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Subcontext Γ)
    (ρ : Term (interval Γ)) (b : OpenBox (reindex Q p) φ ρ) :
    Term (homogeneousPath (reindex Q p) (F.fill p φ ρ b) (G.fill p φ ρ b)) :=
  comparison φ _ _
    (fun x hx => ((hF.fills p φ ρ b).2 x hx).trans ((hG.fills p φ ρ b).2 x hx).symm)
    ρ ((hF.fills p φ ρ b).1.trans (hG.fills p φ ρ b).1.symm) (F.reindex p) (hF.reindex p)

theorem fillers_tube {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Subcontext Γ)
    (ρ : Term (interval Γ)) (b : OpenBox (reindex Q p) φ ρ) (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Holds x)
    {y : (total (interval Γ)).Elements} (f : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((fillers F G hF hG p φ ρ b).val x).val.val f r =
      b.tube.val y ((φ.reindex (projection (interval Γ))).natural f hx) :=
  (comparison_tube φ _ _ _ ρ _ (F.reindex p) (hF.reindex p) x hx f r).trans
    ((hF.fills p φ ρ b).2 y _)

theorem fillers_cap {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Subcontext Γ)
    (ρ : Term (interval Γ)) (b : OpenBox (reindex Q p) φ ρ) (x : Γ.Elements)
    (r : (interval (total (interval Γ))).obj ((graph ρ).mapElements.obj x)) :
    ((fillers F G hF hG p φ ρ b).val ((graph ρ).mapElements.obj x)).val.val (𝟙 _) r =
      b.base.val x := by
  have e := comparison_initial φ (F.fill p φ ρ b) (G.fill p φ ρ b)
    (fun y hy => ((hF.fills p φ ρ b).2 y hy).trans ((hG.fills p φ ρ b).2 y hy).symm)
    ρ ((hF.fills p φ ρ b).1.trans (hG.fills p φ ρ b).1.symm) (F.reindex p) (hF.reindex p)
  exact (congrArg (fun q => (q.val x).val.val (𝟙 _) r) e).trans
    (congrArg (fun q => q.val x) (hF.fills p φ ρ b).1)


section Substitution
variable {Δ : Context.{u}} (σ : Δ ⟶ Γ)

def pathSubstitutionIso :
    reindex (homogeneousPath A s t) (liftSub (interval Γ) σ) ≅
      homogeneousPath (reindex A (liftSub (interval Γ) σ))
        (Term.reindex s (liftSub (interval Γ) σ)) (Term.reindex t (liftSub (interval Γ) σ)) :=
  pathReindexIso (reindex A (projection (interval (total (interval Γ))))) s t
    (liftSub (interval Γ) σ)

theorem box_reindex :
    (box (φ.reindex σ) (Term.reindex s (liftSub (interval Γ) σ))
      (Term.reindex t (liftSub (interval Γ) σ))
      (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
      (Term.reindex ρ σ) (congrArg (fun q => Term.reindex q σ) h)).map (pathSubstitutionIso s t σ).inv =
        (box φ s t hs ρ h).reindex σ := by
  let i := pathSubstitutionIso s t σ
  have e : ((box φ s t hs ρ h).reindex σ).map i.hom =
      box (φ.reindex σ) (Term.reindex s (liftSub (interval Γ) σ))
        (Term.reindex t (liftSub (interval Γ) σ))
        (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
        (Term.reindex ρ σ) (congrArg (fun q => Term.reindex q σ) h) := by
    apply OpenBox.ext
    · apply PartialSection.ext
      intro x hx
      apply Subtype.ext
      apply PiElement.ext
      intro y f r
      rfl
    · apply Term.ext
      intro x
      apply Subtype.ext
      apply PiElement.ext
      intro y f r
      rfl
  rw [← e]
  apply OpenBox.ext
  · apply PartialSection.ext
    intro x hx
    exact i.hom_inv_id_app_apply x _
  · apply Term.ext
    intro x
    exact i.hom_inv_id_app_apply ((graph (Term.reindex ρ σ)).mapElements.obj x) _

/-- Substitution preserves the whole comparison through the actual path-family isomorphism. -/
theorem comparison_reindex :
    Term.map (pathSubstitutionIso s t σ).hom
      (Term.reindex (comparison φ s t hs ρ h F hF) (liftSub (interval Γ) σ)) =
    comparison (φ.reindex σ) (Term.reindex s (liftSub (interval Γ) σ))
      (Term.reindex t (liftSub (interval Γ) σ))
      (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
      (Term.reindex ρ σ) (congrArg (fun q => Term.reindex q σ) h)
      (F.reindex (liftSub (interval Γ) σ)) (hF.reindex _) := by
  let τ := liftSub (interval Γ) σ
  let i := pathSubstitutionIso s t σ
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t
  have e : (FP.reindex τ).transport i =
      pathFilling ((F.reindex τ).reindex (projection (interval (total (interval Δ)))))
        ((hF.reindex τ).reindex _) (Term.reindex s τ) (Term.reindex t τ) :=
    pathFilling_reindex_iso
      (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) s t τ
  let b' := box (φ.reindex σ) (Term.reindex s τ) (Term.reindex t τ)
    (fun x hx => hs (τ.mapElements.obj x) hx)
    (Term.reindex ρ σ) (congrArg (fun q => Term.reindex q σ) h)
  have eb : b'.map i.inv = (box φ s t hs ρ h).reindex σ :=
    box_reindex φ s t hs ρ h σ
  have eu := (pathFilling_lawful
    (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) s t).uniform
      (𝟙 _) φ ρ (box φ s t hs ρ h) σ
  exact (congrArg (Term.map i.hom) eu.symm).trans
    ((congrArg (fun bb => Term.map i.hom (FP.fill τ (φ.reindex σ) (Term.reindex ρ σ) bb)) eb.symm).trans
      (congrArg (fun FF => FF.fill (𝟙 _) (φ.reindex σ) (Term.reindex ρ σ) b') e))

end Substitution

end SquareKit.Cubical.Cartesian.RelativeFillingComparison

namespace SquareKit.Cubical.Cartesian.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (φ : Subcontext Γ) (ρ : Term (interval Γ)) (b : OpenBox A φ ρ)

/-- Compare a mapped filler with an independently selected target filler. -/
noncomputable def mappedFillers : Term (homogeneousPath B
    (Term.map f (F.fill (𝟙 _) φ ρ b)) (G.fill (𝟙 _) φ ρ (OpenBox.map f b))) :=
  comparison φ _ _
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ ρ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).2 x hx).symm)
    ρ ((congrArg (Term.map (Functor.whiskerLeft (graph ρ).mapElements f))
      (hF.fills (𝟙 _) φ ρ b).1).trans (hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).1.symm)
    G hG

theorem mappedFillers_tube (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Holds x)
    {y : (total (interval Γ)).Elements} (g : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((mappedFillers f F G hF hG φ ρ b).val x).val.val g r =
      f.app y (b.tube.val y ((φ.reindex (projection (interval Γ))).natural g hx)) :=
  (comparison_tube φ _ _ _ ρ _ G hG x hx g r).trans
    (congrArg (f.app y) ((hF.fills (𝟙 _) φ ρ b).2 y _))

theorem mappedFillers_cap (x : Γ.Elements)
    (r : (interval (total (interval Γ))).obj ((graph ρ).mapElements.obj x)) :
    ((mappedFillers f F G hF hG φ ρ b).val ((graph ρ).mapElements.obj x)).val.val
      (𝟙 _) r = f.app ((graph ρ).mapElements.obj x) (b.base.val x) := by
  have e := comparison_initial φ (Term.map f (F.fill (𝟙 _) φ ρ b))
    (G.fill (𝟙 _) φ ρ (OpenBox.map f b))
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ ρ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).2 x hx).symm)
    ρ ((congrArg (Term.map (Functor.whiskerLeft (graph ρ).mapElements f))
      (hF.fills (𝟙 _) φ ρ b).1).trans (hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).1.symm) G hG
  exact (congrArg (fun q => (q.val x).val.val (𝟙 _) r) e).trans
    (congrArg (fun q => f.app ((graph ρ).mapElements.obj x) (q.val x))
      (hF.fills (𝟙 _) φ ρ b).1)

end SquareKit.Cubical.Cartesian.RelativeFillingComparison

namespace SquareKit.Cubical.Cartesian.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (φ : Subcontext Γ) (ρ : Term (interval Γ)) (b : OpenBox A φ ρ)

private theorem comparison_body_congr {Ξ : Context.{u}} {D : Family (total (interval Ξ))}
    (ψ : Subcontext Ξ) (ρ : Term (interval Ξ)) (s₁ t₁ s₂ t₂ : Term D)
    (hs₁ : ∀ x, (ψ.reindex (projection (interval Ξ))).Holds x → s₁.val x = t₁.val x)
    (hs₂ : ∀ x, (ψ.reindex (projection (interval Ξ))).Holds x → s₂.val x = t₂.val x)
    (h₁ : Term.reindex s₁ (graph ρ) = Term.reindex t₁ (graph ρ))
    (h₂ : Term.reindex s₂ (graph ρ) = Term.reindex t₂ (graph ρ))
    (K : Filling D) (hK : K.Lawful) (es : s₁ = s₂) (et : t₁ = t₂) :
    pathApp (comparison ψ s₁ t₁ hs₁ ρ h₁ K hK) =
      pathApp (comparison ψ s₂ t₂ hs₂ ρ h₂ K hK) := by
  subst s₂
  subst t₂
  rfl

theorem mappedFillers_body_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    pathApp (mappedFillers (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)
      (F.reindex (liftSub (interval Γ) σ)) (G.reindex (liftSub (interval Γ) σ))
      (hF.reindex _) (hG.reindex _) (φ.reindex σ) (Term.reindex ρ σ) (b.reindex σ)) =
    Term.reindex (pathApp (mappedFillers f F G hF hG φ ρ b))
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) := by
  have e := congrArg pathApp (comparison_reindex φ
    (Term.map f (F.fill (𝟙 _) φ ρ b)) (G.fill (𝟙 _) φ ρ (OpenBox.map f b))
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ ρ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).2 x hx).symm)
    ρ ((congrArg (Term.map (Functor.whiskerLeft (graph ρ).mapElements f))
      (hF.fills (𝟙 _) φ ρ b).1).trans (hG.fills (𝟙 _) φ ρ (OpenBox.map f b)).1.symm) G hG σ)
  have eF := hF.uniform (𝟙 _) φ ρ b σ
  have eG := hG.uniform (𝟙 _) φ ρ (OpenBox.map f b) σ
  exact (comparison_body_congr (φ.reindex σ) (Term.reindex ρ σ) _ _ _ _ _ _ _ _
    (G.reindex (liftSub (interval Γ) σ)) (hG.reindex _)
    (congrArg (Term.map (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)) eF)
    eG).trans e.symm

end SquareKit.Cubical.Cartesian.RelativeFillingComparison

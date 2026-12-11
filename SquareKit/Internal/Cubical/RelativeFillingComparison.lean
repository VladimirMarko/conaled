import SquareKit.Internal.Cubical.PathFillingSubstitution
import SquareKit.Internal.Cubical.HomotopyEquivalences

/-! Comparisons of actual fillers retain their common cap and tube. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family (total (interval Γ))}
    (φ : Cofibration Γ) (s t : Term A)
    (hs : ∀ x, (φ.reindex (projection (interval Γ))).Full x → s.val x = t.val x)

def tube : PartialSection (homogeneousPath A s t)
    (φ.reindex (projection (interval Γ))) where
  val x hx := ⟨{
    val := fun {_y} _f _r => s.val _
    naturality := fun _f g _r => s.property g },
    fun f => ⟨rfl, hs _ ((φ.reindex (projection (interval Γ))).full_natural f hx)⟩⟩
  property f hx := by
    apply Subtype.ext
    apply PiElement.ext
    intro y g r
    rfl

variable (h : s.reindex (endpointSub Γ false) = t.reindex (endpointSub Γ false))

def initial : Term (reindex (homogeneousPath A s t) (endpointSub Γ false)) where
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

def box : OpenBox (homogeneousPath A s t) φ where
  tube := tube φ s t hs
  base := initial s t h
  boundary x hx := by
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    rfl

variable (F : Filling A) (hF : F.Lawful)

/-- Compare sections with a common cap, fixing their shared tube. -/
noncomputable def comparison : Term (homogeneousPath A s t) :=
  (pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t).fill (𝟙 _) φ (box φ s t hs h)

theorem comparison_initial :
    (comparison φ s t hs h F hF).reindex (endpointSub Γ false) = initial s t h :=
  (pathFilling_fills (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t (𝟙 _) φ (box φ s t hs h)).1

theorem comparison_tube (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Full x)
    {y : (total (interval Γ)).Elements} (f : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((comparison φ s t hs h F hF).val x).val.val f r = s.val y :=
  congrArg (fun p => p.val.val f r)
    ((pathFilling_fills (F.reindex (projection (interval (total (interval Γ)))))
      (hF.reindex _) s t (𝟙 _) φ (box φ s t hs h)).2 x hx)

/-- Independent lawful fillings of the same open box are compared relative to its boundary. -/
noncomputable def fillers {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Cofibration Γ)
    (b : OpenBox (reindex Q p) φ) :
    Term (homogeneousPath (reindex Q p) (F.fill p φ b) (G.fill p φ b)) :=
  comparison φ _ _
    (fun x hx => ((hF.fills p φ b).2 x hx).trans ((hG.fills p φ b).2 x hx).symm)
    ((hF.fills p φ b).1.trans (hG.fills p φ b).1.symm) (F.reindex p) (hF.reindex p)

theorem fillers_tube {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Cofibration Γ)
    (b : OpenBox (reindex Q p) φ) (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Full x)
    {y : (total (interval Γ)).Elements} (f : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((fillers F G hF hG p φ b).val x).val.val f r =
      b.tube.val y ((φ.reindex (projection (interval Γ))).full_natural f hx) :=
  (comparison_tube φ _ _ _ _ (F.reindex p) (hF.reindex p) x hx f r).trans
    ((hF.fills p φ b).2 y _)

theorem fillers_cap {Ξ : Context.{u}} {Q : Family Ξ}
    (F G : Filling Q) (hF : F.Lawful) (hG : G.Lawful)
    (p : total (interval Γ) ⟶ Ξ) (φ : Cofibration Γ)
    (b : OpenBox (reindex Q p) φ) (x : Γ.Elements)
    (r : (interval (total (interval Γ))).obj ((endpointSub Γ false).mapElements.obj x)) :
    ((fillers F G hF hG p φ b).val ((endpointSub Γ false).mapElements.obj x)).val.val (𝟙 _) r =
      b.base.val x := by
  have e := comparison_initial φ (F.fill p φ b) (G.fill p φ b)
    (fun y hy => ((hF.fills p φ b).2 y hy).trans ((hG.fills p φ b).2 y hy).symm)
    ((hF.fills p φ b).1.trans (hG.fills p φ b).1.symm) (F.reindex p) (hF.reindex p)
  exact (congrArg (fun q => (q.val x).val.val (𝟙 _) r) e).trans
    (congrArg (fun q => q.val x) (hF.fills p φ b).1)

section Substitution
variable {Δ : Context.{u}} (σ : Δ ⟶ Γ)

def pathSubstitutionIso :
    reindex (homogeneousPath A s t) (liftSub (interval Γ) σ) ≅
      homogeneousPath (reindex A (liftSub (interval Γ) σ))
        (s.reindex (liftSub (interval Γ) σ)) (t.reindex (liftSub (interval Γ) σ)) :=
  pathReindexIso (reindex A (projection (interval (total (interval Γ))))) s t
    (liftSub (interval Γ) σ)

theorem box_reindex :
    (box (φ.reindex σ) (s.reindex (liftSub (interval Γ) σ))
      (t.reindex (liftSub (interval Γ) σ))
      (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
      (congrArg (fun q => q.reindex σ) h)).map (pathSubstitutionIso s t σ).inv =
        (box φ s t hs h).reindex σ := by
  let i := pathSubstitutionIso s t σ
  have e : ((box φ s t hs h).reindex σ).map i.hom =
      box (φ.reindex σ) (s.reindex (liftSub (interval Γ) σ))
        (t.reindex (liftSub (interval Γ) σ))
        (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
        (congrArg (fun q => q.reindex σ) h) := by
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
    exact i.hom_inv_id_app_apply ((endpointSub Δ false).mapElements.obj x) _

/-- Substitution preserves the whole comparison through the actual path-family isomorphism. -/
theorem comparison_reindex :
    Term.map (pathSubstitutionIso s t σ).hom
      ((comparison φ s t hs h F hF).reindex (liftSub (interval Γ) σ)) =
    comparison (φ.reindex σ) (s.reindex (liftSub (interval Γ) σ))
      (t.reindex (liftSub (interval Γ) σ))
      (fun x hx => hs ((liftSub (interval Γ) σ).mapElements.obj x) hx)
      (congrArg (fun q => q.reindex σ) h)
      (F.reindex (liftSub (interval Γ) σ)) (hF.reindex _) := by
  let τ := liftSub (interval Γ) σ
  let i := pathSubstitutionIso s t σ
  let FP := pathFilling (F.reindex (projection (interval (total (interval Γ)))))
    (hF.reindex _) s t
  have e : (FP.reindex τ).transport i =
      pathFilling ((F.reindex τ).reindex (projection (interval (total (interval Δ)))))
        ((hF.reindex τ).reindex _) (s.reindex τ) (t.reindex τ) :=
    pathFilling_reindex_iso
      (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) s t τ
  let b' := box (φ.reindex σ) (s.reindex τ) (t.reindex τ)
    (fun x hx => hs (τ.mapElements.obj x) hx)
    (congrArg (fun q => q.reindex σ) h)
  have eb : b'.map i.inv = (box φ s t hs h).reindex σ :=
    box_reindex φ s t hs h σ
  have eu := (pathFilling_lawful
    (F.reindex (projection (interval (total (interval Γ))))) (hF.reindex _) s t).uniform
      (𝟙 _) φ (box φ s t hs h) σ
  exact (congrArg (Term.map i.hom) eu.symm).trans
    ((congrArg (fun bb => Term.map i.hom (FP.fill τ (φ.reindex σ) bb)) eb.symm).trans
      (congrArg (fun FF => FF.fill (𝟙 _) (φ.reindex σ) b') e))

end Substitution

end SquareKit.Cubical.Presheaf.RelativeFillingComparison

namespace SquareKit.Cubical.Presheaf.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (φ : Cofibration Γ) (b : OpenBox A φ)

/-- Compare a mapped filler with an independently selected target filler. -/
noncomputable def mappedFillers : Term (homogeneousPath B
    (Term.map f (F.fill (𝟙 _) φ b)) (G.fill (𝟙 _) φ (b.map f))) :=
  comparison φ _ _
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ (b.map f)).2 x hx).symm)
    ((congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (hF.fills (𝟙 _) φ b).1).trans (hG.fills (𝟙 _) φ (b.map f)).1.symm)
    G hG

theorem mappedFillers_tube (x : (total (interval Γ)).Elements)
    (hx : (φ.reindex (projection (interval Γ))).Full x)
    {y : (total (interval Γ)).Elements} (g : x ⟶ y)
    (r : (interval (total (interval Γ))).obj y) :
    ((mappedFillers f F G hF hG φ b).val x).val.val g r =
      f.app y (b.tube.val y ((φ.reindex (projection (interval Γ))).full_natural g hx)) :=
  (comparison_tube φ _ _ _ _ G hG x hx g r).trans
    (congrArg (f.app y) ((hF.fills (𝟙 _) φ b).2 y _))

theorem mappedFillers_cap (x : Γ.Elements)
    (r : (interval (total (interval Γ))).obj ((endpointSub Γ false).mapElements.obj x)) :
    ((mappedFillers f F G hF hG φ b).val ((endpointSub Γ false).mapElements.obj x)).val.val
      (𝟙 _) r = f.app ((endpointSub Γ false).mapElements.obj x) (b.base.val x) := by
  have e := comparison_initial φ (Term.map f (F.fill (𝟙 _) φ b))
    (G.fill (𝟙 _) φ (b.map f))
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ (b.map f)).2 x hx).symm)
    ((congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (hF.fills (𝟙 _) φ b).1).trans (hG.fills (𝟙 _) φ (b.map f)).1.symm) G hG
  exact (congrArg (fun q => (q.val x).val.val (𝟙 _) r) e).trans
    (congrArg (fun q => f.app ((endpointSub Γ false).mapElements.obj x) (q.val x))
      (hF.fills (𝟙 _) φ b).1)

end SquareKit.Cubical.Presheaf.RelativeFillingComparison

namespace SquareKit.Cubical.Presheaf.RelativeFillingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family (total (interval Γ))}
    (f : A ⟶ B) (F : Filling A) (G : Filling B) (hF : F.Lawful) (hG : G.Lawful)
    (φ : Cofibration Γ) (b : OpenBox A φ)

private theorem comparison_body_congr {Ξ : Context.{u}} {D : Family (total (interval Ξ))}
    (ψ : Cofibration Ξ) (s₁ t₁ s₂ t₂ : Term D)
    (hs₁ : ∀ x, (ψ.reindex (projection (interval Ξ))).Full x → s₁.val x = t₁.val x)
    (hs₂ : ∀ x, (ψ.reindex (projection (interval Ξ))).Full x → s₂.val x = t₂.val x)
    (h₁ : s₁.reindex (endpointSub Ξ false) = t₁.reindex (endpointSub Ξ false))
    (h₂ : s₂.reindex (endpointSub Ξ false) = t₂.reindex (endpointSub Ξ false))
    (K : Filling D) (hK : K.Lawful) (es : s₁ = s₂) (et : t₁ = t₂) :
    pathApp (comparison ψ s₁ t₁ hs₁ h₁ K hK) =
      pathApp (comparison ψ s₂ t₂ hs₂ h₂ K hK) := by
  subst s₂
  subst t₂
  rfl

theorem mappedFillers_body_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    pathApp (mappedFillers (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)
      (F.reindex (liftSub (interval Γ) σ)) (G.reindex (liftSub (interval Γ) σ))
      (hF.reindex _) (hG.reindex _) (φ.reindex σ) (b.reindex σ)) =
    (pathApp (mappedFillers f F G hF hG φ b)).reindex
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) := by
  have e := congrArg pathApp (comparison_reindex φ
    (Term.map f (F.fill (𝟙 _) φ b)) (G.fill (𝟙 _) φ (b.map f))
    (fun x hx => (congrArg (f.app x) ((hF.fills (𝟙 _) φ b).2 x hx)).trans
      ((hG.fills (𝟙 _) φ (b.map f)).2 x hx).symm)
    ((congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (hF.fills (𝟙 _) φ b).1).trans (hG.fills (𝟙 _) φ (b.map f)).1.symm) G hG σ)
  have eF := hF.uniform (𝟙 _) φ b σ
  have eG := hG.uniform (𝟙 _) φ (b.map f) σ
  exact (comparison_body_congr (φ.reindex σ) _ _ _ _ _ _ _ _
    (G.reindex (liftSub (interval Γ) σ)) (hG.reindex _)
    (congrArg (Term.map (Functor.whiskerLeft (liftSub (interval Γ) σ).mapElements f)) eF)
    eG).trans e.symm

end SquareKit.Cubical.Presheaf.RelativeFillingComparison

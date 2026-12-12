import SquareKit.SplitPresheaf
import SquareKit.Internal.PresheafFamilyClassification
import SquareKit.Internal.Cubical.SmoothModes
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothPullbackPatch

/-! A code on a mixed representable carries a split family and its
chosen composition. A local code also carries the patch and inverse.
Restriction pulls back the operations on actual total spaces. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
universe u
namespace Mixed
abbrev Base := Context.{u} (Site × Cube)
def presentation : Base.{u} ≌ Ordinary.{u} :=
  ((prodOpEquiv Site (D := Cube)).congrLeft (E := Type u)).trans Functor.currying.symm

open SplitPresheaf IndexedTree
variable {Γ Δ Θ : Base.{u}}
abbrev display (A : Ty Γ) := presentation.functor.map (p A)

theorem square (A : Ty Γ) (σ : Δ ⟶ Γ) :
    IsPullback (presentation.functor.map (lift A σ)) (display (tySub A σ))
      (display A) (presentation.functor.map σ) :=
  (extension_pullback A σ).map _

/-- The chosen operation is part of the data. -/
structure Filled (Γ : Base.{u}) where
  family : Ty Γ
  comp : Composition (display family)
  lawful : comp.Lawful

def Filled.reindex (D : Filled Γ) (σ : Δ ⟶ Γ) : Filled Δ where
  family := tySub D.family σ
  comp := Composition.pull D.lawful (square _ σ)
  lawful := Composition.pull_lawful D.lawful (square _ σ)

theorem Filled.eq_of_comp {A : Ty Γ} {F G : Composition (display A)}
    {h : F.Lawful} {k : G.Lawful} (v : F = G) :
    Filled.mk A F h = Filled.mk A G k := by
  subst G
  rfl

theorem self_square (A : Ty Γ) : IsPullback (𝟙 _) (display A) (display A) (𝟙 _) :=
  square A (𝟙 Γ)

theorem Filled.reindex_id (D : Filled Γ) : D.reindex (𝟙 Γ) = D :=
  eq_of_comp (Composition.pull_id D.lawful (self_square _))

theorem Filled.reindex_comp (D : Filled Γ) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    (D.reindex σ).reindex τ = D.reindex (τ ≫ σ) :=
  eq_of_comp (Composition.pull_paste D.lawful (square _ σ) (square _ τ))

def filledSystem : System.{u} (Site × Cube) where
  Data := Filled
  restrict := Filled.reindex
  restrict_id := Filled.reindex_id
  restrict_comp := Filled.reindex_comp

structure Local (Γ : Base.{u}) extends Filled Γ where
  patch : Patching (Projection.ofMap (display family))

def Local.reindex (D : Local Γ) (σ : Δ ⟶ Γ) : Local Δ :=
  ⟨D.toFilled.reindex σ, D.patch.pull (square _ σ)⟩

theorem Local.eq_of_operations {A : Ty Γ} {F G : Composition (display A)}
    {h : F.Lawful} {k : G.Lawful} {R T : Patching (Projection.ofMap (display A))}
    (e : F = G) (d : R = T) :
    Local.mk ⟨A,F,h⟩ R = Local.mk ⟨A,G,k⟩ T := by
  subst G T
  rfl

theorem Local.reindex_id (D : Local Γ) : D.reindex (𝟙 Γ) = D :=
  eq_of_operations (Composition.pull_id D.lawful (self_square _)) (D.patch.pull_id (self_square _))

theorem Local.reindex_comp (D : Local Γ) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    (D.reindex σ).reindex τ = D.reindex (τ ≫ σ) :=
  eq_of_operations (Composition.pull_paste D.lawful (square _ σ) (square _ τ))
    (D.patch.pull_paste (square _ σ) (square _ τ))

def localSystem : System.{u} (Site × Cube) where
  Data := Local
  restrict := Local.reindex
  restrict_id := Local.reindex_id
  restrict_comp := Local.reindex_comp

def forgetPatch : localSystem.{u}.dataFunctor ⟶ filledSystem.dataFunctor where
  app _ := TypeCat.ofHom Local.toFilled
  naturality _ _ _ := rfl

def underlying : filledSystem.{u}.dataFunctor ⟶ PresheafFamily.system.dataFunctor where
  app _ := TypeCat.ofHom Filled.family
  naturality _ _ _ := rfl

open PresheafFamily.Projection

abbrev filledDecode := decoder underlying.{u}
abbrev localDecode := decoder (forgetPatch.{u} ≫ underlying)

def filledRecovery (D : Filled Γ) :
    filledSystem.decode filledDecode (filledSystem.code D) ≅ D.family :=
  recovery underlying D

def localRecovery (D : Local Γ) :
    localSystem.decode localDecode (localSystem.code D) ≅ D.family :=
  recovery (forgetPatch ≫ underlying) D

variable {A W : Ordinary.{u}} (π : A ⟶ W)

/-- Pass from an arbitrary display to its actual fibers. -/
abbrev flat := presentation.{u}.inverse
abbrev fiber := ElementFamilies.fibers (flat.obj W) (Over.mk (flat.map π))

def totalIso : presentation.functor.obj (extension (fiber π)) ≅ A :=
  presentation.functor.mapIso ((Over.forget _).mapIso (ElementFamilies.reconstruction _
    (Over.mk (flat.map π)))) ≪≫ presentation.counitIso.app A

theorem total_square :
    IsPullback (totalIso π).hom (display (fiber π)) π (presentation.counitIso.app W).hom := by
  apply IsPullback.of_horiz_isIso
  constructor
  let d := ElementFamilies.reconstruction _ (Over.mk (flat.map π))
  have e : d.hom.left ≫ flat.map π = p (fiber π) := d.hom.w
  change (presentation.functor.map d.hom.left ≫ (presentation.counitIso.app A).hom) ≫ π =
    presentation.functor.map (p (fiber π)) ≫ _
  have n : presentation.functor.map (flat.map π) ≫ (presentation.counitIso.app W).hom =
      (presentation.counitIso.app A).hom ≫ π := presentation.counitIso.hom.naturality π
  exact (Category.assoc _ _ _).trans ((congrArg (presentation.functor.map d.hom.left ≫ ·) n.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (presentation.counitIso.app W).hom)
      ((presentation.functor.map_comp _ _).symm.trans (congrArg presentation.functor.map e)))))

def ofComposition {F : Composition π} (hF : F.Lawful) : Filled (flat.obj W) where
  family := fiber π
  comp := Composition.pull hF (total_square π)
  lawful := Composition.pull_lawful hF (total_square π)

def ofLocal (R : Patching (Projection.ofMap π)) {F : Composition π} (hF : F.Lawful) :
    Local (flat.obj W) := ⟨ofComposition π hF, R.pull (total_square π)⟩
end Mixed
end SquareKit.Cubical.SmoothModes

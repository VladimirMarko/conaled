import SquareKit.SmoothRealPointCovers
import SquareKit.Internal.Cubical.Presheaf
import SquareKit.Internal.GeometricDirectChange
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! The two context actions before localization. The smooth point gives
a common middle functor. Ordinary sheafness here concerns diagrams of
cubical sets and does not establish coherent cubical descent. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite SmoothOpenSite Presheaf Internal
universe u

abbrev point : Site := op (free 0)

def pointTerminal : IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun Y => ((freeHomEquiv 0 Y.unop).symm Fin.elim0).op)
    (fun Y m => by
      apply Quiver.Hom.unop_inj
      apply (freeHomEquiv 0 Y.unop).injective
      exact funext fun i => i.elim0)

theorem point_mem {X : Site} (S : Sieve X) (hS : S ∈ SmoothOpenSite.topology X) (x : point ⟶ X) :
    S x := by
  obtain ⟨Y, f, hf, y, rfl⟩ := realPoint_lift S hS x
  exact S.downward_closed hf y

abbrev Ordinary := Siteᵒᵖ ⥤ Context.{u}

/-- Smooth constant presheaf left adjoint to point evaluation. -/
def constantMode : GeometricMorphism Ordinary.{u} Context.{u} :=
  .ofAdjunction (constantPresheafAdj Context pointTerminal)

/-- Point evaluation left adjoint to the product over all real points. -/
def pointMode : GeometricMorphism Context.{u} Ordinary.{u} :=
  .ofAdjunction (evaluationAdjunctionLeft Context (op point))

theorem common_restriction : constantMode.{u}.directImage = pointMode.{u}.inverseImage := rfl

theorem constant_unit (K : Context.{u}) : constantMode.adjunction.unit.app K = 𝟙 K :=
  constantPresheafAdj_unit_app Context pointTerminal K

theorem recover_constant (K : Context.{u}) :
    pointMode.inverseImage.obj (constantMode.inverseImage.obj K) = K := rfl

theorem point_unique (f : op point ⟶ op point) : f = 𝟙 _ := by
  have h := pointTerminal.hom_ext (Y := point) f.unop (𝟙 point)
  exact congrArg Quiver.Hom.op h

/-- Evaluation at the identity recovers the entire input cubical set. -/
def recoverCodiscrete (K : Context.{u}) :
    pointMode.inverseImage.obj (pointMode.directImage.obj K) ≅ K where
  hom := pointMode.adjunction.counit.app K
  inv := Pi.lift fun _ : op point ⟶ op point => 𝟙 K
  hom_inv_id := by
    change Pi.π (fun _ : op point ⟶ op point => K) (𝟙 _) ≫
      Pi.lift (fun _ : op point ⟶ op point => 𝟙 K) = 𝟙 _
    apply Pi.hom_ext
    intro f
    rw [point_unique f]
    simp
  inv_hom_id := by
    change _ ≫ Pi.π (fun _ : op point ⟶ op point => K) (𝟙 _) = _
    simp

theorem unit_projection (A : Ordinary.{u}) (X : Site) (p : point ⟶ X) :
    (pointMode.adjunction.unit.app A).app (op X) ≫
      Pi.π (fun _ : op X ⟶ op point => A.obj (op point)) p.op = A.map p.op := by
  change Pi.lift (fun f : op X ⟶ op point => A.map f) ≫ _ = _
  simp

/-- Compare the evaluation right adjoint with the existing site point. -/
def codiscreteComparison : pointMode.{u}.directImage ≅
    realPoint.skyscraperPresheafFunctor :=
  pointMode.adjunction.rightAdjointUniq
    (realPoint.skyscraperPresheafAdjunction.ofNatIsoLeft
      (GrothendieckTopology.pointBotPresheafFiberIso.{0} point Context.{u}))

theorem codiscrete_isSheaf (K : Context.{u}) :
    CategoryTheory.Presheaf.IsSheaf SmoothOpenSite.topology (pointMode.directImage.obj K) :=
  (CategoryTheory.Presheaf.isSheaf_of_iso_iff (codiscreteComparison.app K)).mpr
    (realPoint.isSheaf_skyscraperPresheaf K)

theorem constant_counit (A : Ordinary.{u}) (X : Site) :
    (constantMode.adjunction.counit.app A).app (op X) =
      A.map (pointTerminal.from X).op :=
  constantPresheafAdj_counit_app_app Context pointTerminal A (op X)

def emptyProduct (X : Site) (hX : (⊥ : Sieve X) ∈ SmoothOpenSite.topology X)
    (K : Context.{u}) : IsTerminal ((pointMode.directImage.obj K).obj (op X)) := by
  have noPoints (p : op X ⟶ op point) : False := point_mem ⊥ hX p.unop
  change IsTerminal (∏ᶜ fun _ : op X ⟶ op point => K)
  exact IsTerminal.ofUniqueHom (fun _ => Pi.lift fun p => (noPoints p).elim)
    fun _ _ => Pi.hom_ext _ _ fun p => (noPoints p).elim

/-- An empty cover detects why the constant action on raw contexts
cannot simply act on arbitrary local types. -/
def terminalOfConstantSheaf (X : Site) (hX : (⊥ : Sieve X) ∈ SmoothOpenSite.topology X)
    (K : Context.{u})
    (h : CategoryTheory.Presheaf.IsSheaf SmoothOpenSite.topology
      (constantMode.inverseImage.obj K)) : IsTerminal K :=
  Sheaf.isTerminalOfBotCover (⟨_, h⟩ : Sheaf SmoothOpenSite.topology Context.{u}) X hX

/-- A map into the dependent product over all points consists of a
family into the total space whose projection is restriction of the base. -/
def displayedPoints {A : Ordinary.{u}} (Z : Over (pointMode.inverseImage.obj A))
    {W : Ordinary.{u}} (a : W ⟶ A) :
    (Over.mk a ⟶ (pointMode.onSlices A).directImage.obj Z) ≃
      {f : W ⟶ pointMode.directImage.obj Z.left //
        f ≫ pointMode.directImage.map Z.hom = a ≫ pointMode.adjunction.unit.app A} :=
  ((Over.mapPullbackAdj (pointMode.adjunction.unit.app A)).homEquiv (Over.mk a)
    ((Over.post pointMode.directImage).obj Z)).symm.trans
    { toFun := fun f => ⟨f.left, Over.w f⟩
      invFun := fun f => Over.homMk f.val f.property
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end SquareKit.Cubical.SmoothModes

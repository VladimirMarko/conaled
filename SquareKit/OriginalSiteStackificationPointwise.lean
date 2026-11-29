import SquareKit.CoGrothendieckTransport
import SquareKit.PseudofunctorMapping
/-! Coherent inversion of the pointwise equivalence comparing the two homwise corrections. -/
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace SquareKit.OriginalSiteStackificationComposite
universe u v r w
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}
variable (θ : F ⟶ G)
/-- Retain the native comparison cells in the existing heterogeneous transport interface. -/
def comparisonOfStrong : CoGrothendieckTransport.Comparison
    (fun X : C => (θ.app (.mk (op X))).toFunctor) where
  naturality k := Cat.Hom.toNatIso (θ.naturality k.op.toLoc)
  naturality_id X x := by
    have h := congrArg (fun k => k.toNatTrans.app x) (θ.naturality_id (.mk (op X)))
    have he := congrArg (fun z => (θ.app (.mk (op X))).toFunctor.map
      ((F.mapId (.mk (op X))).inv.toNatTrans.app x) ≫ z ≫
      (G.mapId (.mk (op X))).inv.toNatTrans.app ((θ.app (.mk (op X))).toFunctor.obj x)) h
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Category.assoc,
      ← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, 
      Cat.Hom.hom_inv_id_toNatTrans_app, Functor.map_id, eqToHom_refl,
      Category.comp_id, Category.id_comp] at he
    simpa [Cat.Hom.isoMk] using! he
  naturality_comp f g x := by
    have h := θ.naturality_comp_hom_app g.op.toLoc f.op.toLoc x
    have he := congrArg (fun z => (θ.app _).toFunctor.map
      ((F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app x) ≫ z) h
    simp only [← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id,
      Category.id_comp] at he
    simpa [Cat.Hom.isoMk] using! he

variable {E : ∀ X : C, F.obj (.mk (op X)) ⥤ G.obj (.mk (op X))}
/-- Reassemble a coherent transport comparison as a native strong transformation. -/
def strongOfComparison (c : CoGrothendieckTransport.Comparison E) : F ⟶ G where
  app X := (E X.as.unop).toCatHom
  naturality k := Cat.Hom.isoMk (c.naturality k.as.unop)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext x
    have h := c.naturality_id X.as.unop x
    have he := congrArg (fun z => (E X.as.unop).map
      ((F.mapId X).hom.toNatTrans.app x) ≫ z ≫
      (G.mapId X).hom.toNatTrans.app ((E X.as.unop).obj x)) h
    simp only [Category.assoc,
      ← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, 
      Cat.Hom.hom_inv_id_toNatTrans_app, Functor.map_id,
      Category.id_comp,
      op_id, Quiver.Hom.id_toLoc] at he
    simpa [Cat.Hom.isoMk] using! he
  naturality_comp f g := by
    ext x
    have h := c.naturality_comp g.as.unop f.as.unop x
    have he := congrArg (fun z => (E _).map
      ((F.mapComp f g).hom.toNatTrans.app x) ≫ z ≫
      (G.mapComp f g).hom.toNatTrans.app ((E _).obj x)) h
    cases f
    cases g
    dsimp only [Quiver.Hom.toLoc, Opposite.op_unop] at he
    simp only [Category.assoc,
      ← Functor.map_comp_assoc] at he
    simpa [Cat.Hom.isoMk] using! he

variable [∀ X, (θ.app X).toFunctor.IsEquivalence]
/-- The inverse comparison is derived from the original pointwise equivalences. -/
def pointwiseInverse : G ⟶ F :=
  strongOfComparison (CoGrothendieckTransport.inverseComparison
    (fun X : C => (θ.app (.mk (op X))).toFunctor.asEquivalence) (comparisonOfStrong θ))

/-- The original fiber units form a modification. -/
def pointwiseUnit : θ ≫ pointwiseInverse θ ≅ 𝟙 F :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (θ.app X).toFunctor.asEquivalence.unitIso.symm) (by
      intro X Y f
      ext x
      have h := CoGrothendieckTransport.inverseNaturality_unit
        (fun X : C => (θ.app (.mk (op X))).toFunctor.asEquivalence)
        (comparisonOfStrong θ) f.as.unop x
      have he := congrArg (fun z => (θ.app Y).toFunctor.asEquivalence.inverse.map
        ((θ.naturality f).hom.toNatTrans.app x) ≫ z) h
      cases f
      dsimp
      simpa [pointwiseInverse, strongOfComparison, CoGrothendieckTransport.inverseComparison,
        comparisonOfStrong, Cat.Hom.isoMk, Category.assoc, ← Functor.map_comp_assoc, Quiver.Hom.toLoc] using! he)

/-- The original fiber counits form a modification. -/
def pointwiseCounitInv : 𝟙 G ≅ pointwiseInverse θ ≫ θ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (θ.app X).toFunctor.asEquivalence.counitIso.symm) (by
      intro X Y f
      ext x
      have h := CoGrothendieckTransport.inverseNaturality_counit
        (fun X : C => (θ.app (.mk (op X))).toFunctor.asEquivalence)
        (comparisonOfStrong θ) f.as.unop x
      have he := congrArg (fun z => z ≫ (θ.naturality f).hom.toNatTrans.app
        ((θ.app X).toFunctor.asEquivalence.inverse.obj x)) h
      cases f
      dsimp
      simpa [pointwiseInverse, strongOfComparison, CoGrothendieckTransport.inverseComparison,
        comparisonOfStrong, Cat.Hom.isoMk, Category.assoc, Quiver.Hom.toLoc] using! he)


/-- Pointwise equivalence gives a coherent equivalence of pseudofunctors. -/
def pointwiseEquivalence : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (pointwiseUnit θ).symm
    (pointwiseCounitInv θ).symm

instance pointwisePrecomp_isEquivalence (T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) :
    (Bicategory.precomp T θ).IsEquivalence :=
  (HomWhiskering.leftEquivalence (pointwiseEquivalence θ) T).isEquivalence_functor

end SquareKit.OriginalSiteStackificationComposite

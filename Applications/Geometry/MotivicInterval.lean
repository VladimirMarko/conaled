import Applications.Geometry.RelativeAffineLine
import SquareKit.SimplicialPresheaf
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-! The represented relative affine line in raw simplicial presheaves.
Its interval parameter is algebraic; no motivic localization is asserted. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped AlgebraicGeometry
namespace AlgebraicGeometry.Motivic.Interval
open RelativeAffineLine
universe u v
variable {S : Scheme.{u}}

/-- All simplicial degrees are retained on the full smooth finite-presentation site. -/
abbrev Presheaf (S : Scheme.{u}) := (SmoothSite S)ᵒᵖ ⥤ SSet.{max (u+1) v}
/-- The interval is the discrete representable of the native relative affine line. -/
abbrev I (S : Scheme.{u}) : Presheaf.{u,v} S := SquareKit.SimplicialPresheaf.repr.{u+1,u,v} (siteObject S)

/-- Native global sections recover every morphism to the interval, over its base. -/
def pointEquiv (X : SmoothSite S) : (X ⟶ siteObject S) ≃ Γ(X.left, ⊤) where
  toFun a := a.left.appTop (coordinate S)
  invFun a := MorphismProperty.Over.homMk (ofSection X.hom a) (ofSection_projection X.hom a)
  left_inv a := by
    apply MorphismProperty.Over.Hom.ext
    change ofSection X.hom (a.left.appTop (coordinate S)) = a.left
    have w : a.left ≫ projection S = X.hom := MorphismProperty.Over.w a
    rw [← w]
    exact ofSection_appTop a.left
  right_inv a := ofSection_coordinate X.hom a

@[simp] lemma pointEquiv_symm_left (X : SmoothSite S) (a : Γ(X.left, ⊤)) :
    ((pointEquiv X).symm a).left = ofSection X.hom a := rfl

@[simp] lemma pointEquiv_pre {X Y : SmoothSite S} (f : X ⟶ Y) (a : Y ⟶ siteObject S) :
    pointEquiv X (f ≫ a) = f.left.appTop (pointEquiv Y a) := by
  simp [pointEquiv]

lemma section_pre {X Y : SmoothSite S} (f : X ⟶ Y) (a : Γ(Y.left, ⊤)) :
    f ≫ (pointEquiv Y).symm a = (pointEquiv X).symm (f.left.appTop a) := by
  apply (pointEquiv X).injective
  simp

/-- The zero endpoint, as a morphism from the Cartesian tensor unit. -/
def zero (S : Scheme.{u}) : 𝟙_ (Presheaf.{u,v} S) ⟶ I.{u,v} S where
  app X := { app n := ↾fun _ ↦ ULift.up ((pointEquiv X.unop).symm 0) }
  naturality X Y f := by
    ext n x
    apply ULift.ext
    change (pointEquiv Y.unop).symm 0 = f.unop ≫ (pointEquiv X.unop).symm 0
    simpa using (section_pre f.unop 0).symm

/-- The unit endpoint. -/
def one (S : Scheme.{u}) : 𝟙_ (Presheaf.{u,v} S) ⟶ I.{u,v} S where
  app X := { app n := ↾fun _ ↦ ULift.up ((pointEquiv X.unop).symm 1) }
  naturality X Y f := by
    ext n x
    apply ULift.ext
    change (pointEquiv Y.unop).symm 1 = f.unop ≫ (pointEquiv X.unop).symm 1
    simpa using (section_pre f.unop 1).symm

/-- Multiplication uses the two coordinate sections and the constructed scheme map. -/
def mul (S : Scheme.{u}) : I.{u,v} S ⊗ I.{u,v} S ⟶ I.{u,v} S where
  app X := { app n := ↾fun p ↦ ULift.up ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.1.down * pointEquiv X.unop p.2.down)) }
  naturality X Y f := by
    ext n p
    apply ULift.ext
    apply (pointEquiv Y.unop).injective
    change pointEquiv Y.unop ((pointEquiv Y.unop).symm
      (pointEquiv Y.unop (f.unop ≫ p.1.down) * pointEquiv Y.unop (f.unop ≫ p.2.down))) =
      pointEquiv Y.unop (f.unop ≫ (pointEquiv X.unop).symm _)
    simp

/-- The presheaf operation is observed by the actual scheme multiplication. -/
lemma mul_scheme (X : SmoothSite S) (a b : X ⟶ siteObject S) :
    ((pointEquiv X).symm (pointEquiv X a * pointEquiv X b)).left =
      pairSections X.hom (pointEquiv X a) (pointEquiv X b) ≫ multiply S := by
  simp [multiply_sections]

lemma mul_assoc (S : Scheme.{u}) :
    mul S ▷ I.{u,v} S ≫ mul S = (α_ (I.{u,v} S) (I.{u,v} S) (I.{u,v} S)).hom ≫ I.{u,v} S ◁ mul S ≫ mul S := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop ((pointEquiv X.unop).symm _) * pointEquiv X.unop p.2.down)) =
    pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.1.1.down * pointEquiv X.unop ((pointEquiv X.unop).symm _)))
  simp only [Equiv.apply_symm_apply]
  change (pointEquiv X.unop p.1.1.down * pointEquiv X.unop p.1.2.down) *
    pointEquiv X.unop p.2.down = pointEquiv X.unop p.1.1.down *
      (pointEquiv X.unop p.1.2.down * pointEquiv X.unop p.2.down)
  exact _root_.mul_assoc _ _ _

lemma mul_one_left (S : Scheme.{u}) :
    one S ▷ I.{u,v} S ≫ mul S = (λ_ (I.{u,v} S)).hom := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop ((pointEquiv X.unop).symm 1) * pointEquiv X.unop p.2.down)) =
    pointEquiv X.unop p.2.down
  simp

lemma mul_one_right (S : Scheme.{u}) :
    I.{u,v} S ◁ one S ≫ mul S = (ρ_ (I.{u,v} S)).hom := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.1.down * pointEquiv X.unop ((pointEquiv X.unop).symm 1))) =
    pointEquiv X.unop p.1.down
  simp

lemma mul_comm (S : Scheme.{u}) :
    (β_ (I.{u,v} S) (I.{u,v} S)).hom ≫ mul S = mul S := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.2.down * pointEquiv X.unop p.1.down)) =
    pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.1.down * pointEquiv X.unop p.2.down))
  simp [_root_.mul_comm]

lemma mul_zero_left (S : Scheme.{u}) :
    zero S ▷ I.{u,v} S ≫ mul S = CartesianMonoidalCategory.toUnit _ ≫ zero S := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop ((pointEquiv X.unop).symm 0) * pointEquiv X.unop p.2.down)) =
    pointEquiv X.unop ((pointEquiv X.unop).symm 0)
  simp

lemma mul_zero_right (S : Scheme.{u}) :
    I.{u,v} S ◁ zero S ≫ mul S = CartesianMonoidalCategory.toUnit _ ≫ zero S := by
  ext X n p
  apply ULift.ext
  apply (pointEquiv X.unop).injective
  change pointEquiv X.unop ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.1.down * pointEquiv X.unop ((pointEquiv X.unop).symm 0))) =
    pointEquiv X.unop ((pointEquiv X.unop).symm 0)
  simp

/-- Insert an endpoint as the second coordinate of a Cartesian product. -/
def insert (F : Presheaf.{u,v} S) (e : 𝟙_ (Presheaf.{u,v} S) ⟶ I.{u,v} S) : F ⟶ F ⊗ I.{u,v} S :=
  (ρ_ F).inv ≫ F ◁ e

@[reassoc] lemma insert_naturality {F G : Presheaf.{u,v} S} (a : F ⟶ G)
    (e : 𝟙_ (Presheaf.{u,v} S) ⟶ I.{u,v} S) :
    insert F e ≫ a ▷ I.{u,v} S = a ≫ insert G e := by
  apply NatTrans.ext; funext X
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro p
  rfl

/-- Contract the interval factor of an arbitrary simplicial presheaf product. -/
def contraction (F : Presheaf.{u,v} S) : (F ⊗ I.{u,v} S) ⊗ I.{u,v} S ⟶ F ⊗ I.{u,v} S :=
  (α_ F (I.{u,v} S) (I.{u,v} S)).hom ≫ F ◁ mul S

/-- At one, the entire product is unchanged. -/
@[reassoc] lemma contraction_one (F : Presheaf.{u,v} S) :
    insert (F ⊗ I.{u,v} S) (one S) ≫ contraction F = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  change (p.1, ULift.up ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.2.down * pointEquiv X.unop ((pointEquiv X.unop).symm 1)))) = p
  simp only [Equiv.apply_symm_apply, _root_.mul_one, Equiv.symm_apply_apply]
  cases p; rfl

/-- At zero, the product retracts to its zero section. -/
@[reassoc] lemma contraction_zero (F : Presheaf.{u,v} S) :
    insert (F ⊗ I.{u,v} S) (zero S) ≫ contraction F =
      CartesianMonoidalCategory.fst F (I.{u,v} S) ≫ insert F (zero S) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  change (p.1, ULift.up ((pointEquiv X.unop).symm
    (pointEquiv X.unop p.2.down * pointEquiv X.unop ((pointEquiv X.unop).symm 0)))) =
      (p.1, ULift.up ((pointEquiv X.unop).symm 0))
  simp

/-- The zero section is fixed for every interval parameter. -/
@[reassoc] lemma contraction_fixes_zero (F : Presheaf.{u,v} S) :
    insert F (zero S) ▷ I.{u,v} S ≫ contraction F =
      CartesianMonoidalCategory.fst F (I.{u,v} S) ≫ insert F (zero S) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  change (p.1, ULift.up ((pointEquiv X.unop).symm
    (pointEquiv X.unop ((pointEquiv X.unop).symm 0) * pointEquiv X.unop p.2.down))) =
      (p.1, ULift.up ((pointEquiv X.unop).symm 0))
  simp

/-- The same constructed product contraction applies to any smooth finitely
presented scheme; it requires no affine presentation of that scheme. -/
abbrev representedContraction (X : SmoothSite S) :=
  contraction (SquareKit.SimplicialPresheaf.repr.{u+1,u,v} X)


/-- The two projections of the native product model A¹(X). -/
def productFst (X : SmoothSite S) : productObject X ⟶ X :=
  MorphismProperty.Over.homMk (projection X.left) rfl

def productSnd (X : SmoothSite S) : productObject X ⟶ siteObject S :=
  MorphismProperty.Over.homMk (map X.hom) (by simp [map, productObject, siteObject, SmoothSite.mk])

/-- Pairing into the product is constructed by native affine coordinates. -/
def productLift {X Y : SmoothSite S} (a : Y ⟶ X) (b : Y ⟶ siteObject S) :
    Y ⟶ productObject X :=
  MorphismProperty.Over.homMk (ofSection a.left (pointEquiv Y b)) (by
    change ofSection a.left _ ≫ projection X.left ≫ X.hom = Y.hom
    rw [ofSection_projection_assoc]
    exact MorphismProperty.Over.w a)

@[reassoc (attr := simp)] lemma productLift_fst {X Y : SmoothSite S}
    (a : Y ⟶ X) (b : Y ⟶ siteObject S) : productLift a b ≫ productFst X = a := by
  apply MorphismProperty.Over.Hom.ext
  exact ofSection_projection _ _

@[reassoc (attr := simp)] lemma productLift_snd {X Y : SmoothSite S}
    (a : Y ⟶ X) (b : Y ⟶ siteObject S) : productLift a b ≫ productSnd X = b := by
  apply MorphismProperty.Over.Hom.ext
  change ofSection a.left (pointEquiv Y b) ≫ map X.hom = b.left
  rw [map_ofSection, MorphismProperty.Over.w a]
  exact congrArg (fun k ↦ k.left) ((pointEquiv Y).symm_apply_apply b)

lemma product_hom_ext {X Y : SmoothSite S} {a b : Y ⟶ productObject X}
    (h₁ : a ≫ productFst X = b ≫ productFst X)
    (h₂ : a ≫ productSnd X = b ≫ productSnd X) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  apply (product_square X.hom).hom_ext
  · exact congrArg (fun k ↦ k.left) h₁
  · exact congrArg (fun k ↦ k.left) h₂

@[simp] lemma productLift_eta {X Y : SmoothSite S} (a : Y ⟶ productObject X) :
    productLift (a ≫ productFst X) (a ≫ productSnd X) = a := by
  apply product_hom_ext <;> simp

@[reassoc] lemma productLift_pre {X Y Z : SmoothSite S} (f : Z ⟶ Y)
    (a : Y ⟶ X) (b : Y ⟶ siteObject S) :
    f ≫ productLift a b = productLift (f ≫ a) (f ≫ b) := by
  apply product_hom_ext <;> simp

/-- Recovery of the actual representable product, in every simplicial degree. -/
def productIso (X : SmoothSite S) :
    SquareKit.SimplicialPresheaf.repr.{u+1,u,v} (productObject X) ≅
      SquareKit.SimplicialPresheaf.repr.{u+1,u,v} X ⊗ I.{u,v} S where
  hom :=
    { app Y := { app n := ↾fun a ↦ (ULift.up (a.down ≫ productFst X),
        ULift.up (a.down ≫ productSnd X)) }
      naturality Y Z f := by
        apply NatTrans.ext; funext n
        apply ConcreteCategory.hom_ext; intro a
        change (ULift.up ((f.unop ≫ a.down) ≫ productFst X),
          ULift.up ((f.unop ≫ a.down) ≫ productSnd X)) =
          (ULift.up (f.unop ≫ a.down ≫ productFst X),
          ULift.up (f.unop ≫ a.down ≫ productSnd X))
        simp only [Category.assoc] }
  inv :=
    { app Y := { app n := ↾fun p ↦ ULift.up (productLift p.1.down p.2.down) }
      naturality Y Z f := by
        ext n p
        apply ULift.ext
        exact (productLift_pre f.unop p.1.down p.2.down).symm }
  hom_inv_id := by
    ext Y n a
    apply ULift.ext
    exact productLift_eta a.down
  inv_hom_id := by
    apply NatTrans.ext; funext Y
    apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro p
    change (ULift.up (productLift p.1.down p.2.down ≫ productFst X),
      ULift.up (productLift p.1.down p.2.down ≫ productSnd X)) = p
    simp only [productLift_fst, productLift_snd]
    cases p; rfl

/-- The contraction on the actual represented geometric product, transported by
its proved product comparison. -/
def geometricContraction (X : SmoothSite S) :
    SquareKit.SimplicialPresheaf.repr.{u+1,u,v} (productObject X) ⊗ I.{u,v} S ⟶
      SquareKit.SimplicialPresheaf.repr.{u+1,u,v} (productObject X) :=
  (productIso X).hom ▷ I.{u,v} S ≫ representedContraction X ≫ (productIso X).inv

/-- Every test scheme observes the geometric contraction as `(x,a,t) ↦ (x,a*t)`. -/
lemma geometricContraction_sections (X Y : SmoothSite S) (a : Y ⟶ X)
    (b t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    (((geometricContraction.{u,v} X).app (op Y)).app n
      (ULift.up (productLift a ((pointEquiv Y).symm b)),
        ULift.up ((pointEquiv Y).symm t))).down =
      productLift a ((pointEquiv Y).symm (b*t)) := by
  change productLift (productLift a ((pointEquiv Y).symm b) ≫ productFst X)
    ((pointEquiv Y).symm (pointEquiv Y
      (productLift a ((pointEquiv Y).symm b) ≫ productSnd X) *
        pointEquiv Y ((pointEquiv Y).symm t))) = _
  simp

/-- The represented contraction is the native scheme multiplication on test sections. -/
lemma geometricContraction_scheme_sections (X Y : SmoothSite S) (a : Y ⟶ X)
    (b t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    ((((geometricContraction.{u,v} X).app (op Y)).app n
      (ULift.up (productLift a ((pointEquiv Y).symm b)),
        ULift.up ((pointEquiv Y).symm t))).down).left =
      pairSections a.left b t ≫ multiply X.left := by
  rw [geometricContraction_sections, multiply_sections]
  change ofSection a.left (pointEquiv Y ((pointEquiv Y).symm (b*t))) = _
  rw [Equiv.apply_symm_apply]

/-- Every section observation of the represented contraction commutes with arbitrary
geometric base change. The pullback comparisons are those of `SmoothSite`. -/
lemma geometricContraction_baseChange_sections {T : Scheme.{u}} (f : T ⟶ S)
    (X Y : SmoothSite S) (a : Y ⟶ X) (b t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    ((((geometricContraction.{u,v} ((SmoothSite.baseChange f).obj X)).app
      (op ((SmoothSite.baseChange f).obj Y))).app n
      (ULift.up (productLift ((SmoothSite.baseChange f).map a)
        ((pointEquiv _).symm ((pullback.fst Y.hom f).appTop b))),
        ULift.up ((pointEquiv _).symm ((pullback.fst Y.hom f).appTop t)))).down).left ≫
          map (pullback.fst X.hom f) =
    pullback.fst Y.hom f ≫
      ((((geometricContraction.{u,v} X).app (op Y)).app n
        (ULift.up (productLift a ((pointEquiv Y).symm b)),
          ULift.up ((pointEquiv Y).symm t))).down).left := by
  rw [geometricContraction_sections, geometricContraction_sections]
  change ofSection ((SmoothSite.baseChange f).map a).left
      (pointEquiv _ ((pointEquiv _).symm
      ((pullback.fst Y.hom f).appTop b * (pullback.fst Y.hom f).appTop t))) ≫
        map (pullback.fst X.hom f) = pullback.fst Y.hom f ≫
          ofSection a.left (pointEquiv Y ((pointEquiv Y).symm (b*t)))
  simp only [Equiv.apply_symm_apply]
  rw [map_ofSection, ofSection_naturality]
  congr 1
  · simp [SmoothSite.baseChange]
  · simp

/-- Geometric product recovery transports to representables through the same
fully faithful functor; this is not a Kan extension on all presheaves. -/
def representedProductBaseChange {T : Scheme.{u}} (f : T ⟶ S) (X : SmoothSite S) :
    SquareKit.SimplicialPresheaf.repr.{u+1,u,v}
        (productObject ((SmoothSite.baseChange f).obj X)) ≅
      SquareKit.SimplicialPresheaf.repr.{u+1,u,v}
        ((SmoothSite.baseChange f).obj (productObject X)) :=
  SquareKit.SimplicialPresheaf.reprFunctor.{u+1,u,v}.mapIso (productBaseChangeIso f X)

lemma geometricContraction_one (X : SmoothSite S) :
    insert _ (one S) ≫ geometricContraction.{u,v} X = 𝟙 _ := by
  unfold geometricContraction representedContraction
  rw [← Category.assoc, ← Category.assoc, insert_naturality]
  simp only [Category.assoc, contraction_one_assoc, Iso.hom_inv_id]

lemma geometricContraction_zero (X : SmoothSite S) :
    insert _ (zero S) ≫ geometricContraction.{u,v} X =
      (productIso X).hom ≫ CartesianMonoidalCategory.fst _ _ ≫
        insert _ (zero S) ≫ (productIso X).inv := by
  unfold geometricContraction representedContraction
  rw [← Category.assoc, ← Category.assoc, insert_naturality]
  simp only [Category.assoc, contraction_zero_assoc]

lemma geometricContraction_fixes_zero (X : SmoothSite S) :
    (insert _ (zero S) ≫ (productIso X).inv) ▷ I.{u,v} S ≫ geometricContraction X =
      CartesianMonoidalCategory.fst _ _ ≫ insert _ (zero S) ≫ (productIso X).inv := by
  unfold geometricContraction representedContraction
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
    contraction_fixes_zero_assoc]
/-- The base itself is a smooth finitely presented object. -/
def baseObject (S : Scheme.{u}) : SmoothSite S := SmoothSite.mk (𝟙 S)
/-- The interval projection, bundled in the full smooth site. -/
def projectionMap (S : Scheme.{u}) : siteObject S ⟶ baseObject S :=
  MorphismProperty.Over.homMk (projection S) (by simp [baseObject, siteObject, SmoothSite.mk])

/-- Fully faithful discrete Yoneda transfers the genuine geometric non-isomorphism. -/
lemma represented_projection_not_isIso (S : Scheme.{u}) (h : (0 : Γ(S, ⊤)) ≠ 1) :
    ¬ IsIso (SquareKit.SimplicialPresheaf.reprFunctor.{u+1,u,v}.map (projectionMap S)) := by
  intro hi
  have : IsIso (projectionMap S) := isIso_of_reflects_iso (projectionMap S)
    SquareKit.SimplicialPresheaf.reprFunctor.{u+1,u,v}
  have := Functor.map_isIso
    (MorphismProperty.Over.forget smoothFP ⊤ S ⋙ Over.forget S) (projectionMap S)
  exact projection_not_isIso S h (by assumption)
end AlgebraicGeometry.Motivic.Interval

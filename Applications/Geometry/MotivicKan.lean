import Applications.Geometry.MotivicInterval
import SquareKit.SimplicialPresheafKanCoherence

/-! Ordinary Kan extension along the full smooth finite-presentation base-change functor. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Opposite
open SquareKit.SimplicialPresheaf
namespace AlgebraicGeometry.Motivic.Kan
universe u v
variable {S T U V : Scheme.{u}}

/-- Restriction takes presheaves over the new base back to the old base. -/
abbrev restrict (f : T ⟶ S) : Interval.Presheaf.{u,v} T ⥤ Interval.Presheaf.{u,v} S :=
  SquareKit.SimplicialPresheaf.Kan.restrict (SmoothSite.baseChange f)

/-- The ordinary left adjoint, constructed at the independent coefficient level. -/
abbrev left (f : T ⟶ S) : Interval.Presheaf.{u,v} S ⥤ Interval.Presheaf.{u,v} T :=
  SquareKit.SimplicialPresheaf.Kan.left (SmoothSite.baseChange f)

/-- The constructed ordinary left adjoint is adjoint to restriction. -/
def adjunction (f : T ⟶ S) : left.{u,v} f ⊣ restrict f :=
  SquareKit.SimplicialPresheaf.Kan.adjunction (SmoothSite.baseChange f)

/-- Representable recovery for the full smooth site. -/
def reprIso (f : T ⟶ S) (X : SmoothSite S) :
    (left.{u,v} f).obj (SquareKit.SimplicialPresheaf.repr X) ≅
      SquareKit.SimplicialPresheaf.repr ((SmoothSite.baseChange f).obj X) :=
  SquareKit.SimplicialPresheaf.Kan.reprIso (SmoothSite.baseChange f) X

/-- Recovery of the relative affine line uses its actual geometric pullback comparison. -/
def intervalIso (f : T ⟶ S) : (left.{u,v} f).obj (Interval.I S) ≅ Interval.I T :=
  reprIso f (RelativeAffineLine.siteObject S) ≪≫
    reprFunctor.mapIso (RelativeAffineLine.baseChangeIso f)

/-- The geometric product model is recovered without asserting preservation of all products. -/
def productIso (f : T ⟶ S) (X : SmoothSite S) :
    (left.{u,v} f).obj (SquareKit.SimplicialPresheaf.repr (RelativeAffineLine.productObject X)) ≅
      SquareKit.SimplicialPresheaf.repr (RelativeAffineLine.productObject ((SmoothSite.baseChange f).obj X)) :=
  reprIso f (RelativeAffineLine.productObject X) ≪≫
    reprFunctor.mapIso (RelativeAffineLine.productBaseChangeIso f X).symm

/-- Identity comparison uses the native pullback-to-identity isomorphism. -/
def idIso (S : Scheme.{u}) : left.{u,v} (𝟙 S) ≅ 𝟭 (Interval.Presheaf.{u,v} S) :=
  SquareKit.SimplicialPresheaf.Kan.indexNatIso (SmoothSite.baseChangeId S) ≪≫
    SquareKit.SimplicialPresheaf.Kan.idIso

/-- Composition compares the actual chosen pullbacks before composing Kan extensions. -/
def compIso (f : T ⟶ S) (g : U ⟶ T) : left.{u,v} (g ≫ f) ≅ left f ⋙ left g :=
  SquareKit.SimplicialPresheaf.Kan.indexNatIso (SmoothSite.baseChangeComp f g) ≪≫
    SquareKit.SimplicialPresheaf.Kan.compIso (SmoothSite.baseChange f) (SmoothSite.baseChange g)

/-- Equality of base morphisms induces the corresponding native pullback comparison. -/
def congrIso {f g : T ⟶ S} (e : f = g) : left.{u,v} f ≅ left g :=
  SquareKit.SimplicialPresheaf.Kan.indexNatIso (SmoothSite.baseChangeCongr e)
open SquareKit.SimplicialPresheaf.Kan in
/-- Removing identity base change at the new base agrees with the native comparison. -/
lemma unit_left (f : T ⟶ S) (F : Interval.Presheaf.{u,v} S) :
    (Kan.compIso f (𝟙 T)).hom.app F ≫ (Kan.idIso T).hom.app ((Kan.left f).obj F) =
      (Kan.congrIso (Category.id_comp f)).hom.app F := by
  change indexMap (SmoothSite.baseChangeComp f (𝟙 T)).hom F ≫
      (compIsoObj (SmoothSite.baseChange f) (SmoothSite.baseChange (𝟙 T)) F).hom ≫
      indexMap (SmoothSite.baseChangeId T).hom ((Kan.left f).obj F) ≫
      (idIsoObj ((Kan.left f).obj F)).hom = _
  rw [← indexMap_whiskerLeft_assoc]
  rw [comp_unit_right, Category.comp_id, ← indexMap_comp]
  congr 1
  apply NatTrans.ext; funext X
  exact SmoothSite.baseChange_unit_left f X
open SquareKit.SimplicialPresheaf.Kan in
/-- Removing identity base change at the old base agrees with the native comparison. -/
lemma unit_right (f : T ⟶ S) (F : Interval.Presheaf.{u,v} S) :
    (Kan.compIso (𝟙 S) f).hom.app F ≫ (Kan.left f).map ((Kan.idIso S).hom.app F) =
      (Kan.congrIso (Category.comp_id f)).hom.app F := by
  change indexMap (SmoothSite.baseChangeComp (𝟙 S) f).hom F ≫
      (compIsoObj (SmoothSite.baseChange (𝟙 S)) (SmoothSite.baseChange f) F).hom ≫
      (Kan.left f).map (indexMap (SmoothSite.baseChangeId S).hom F ≫ (idIsoObj F).hom) = _
  rw [Functor.map_comp]
  rw [← indexMap_whiskerRight_assoc]
  rw [comp_unit_left]
  simp only [Category.comp_id]
  rw [← indexMap_comp]
  congr 1
  apply NatTrans.ext; funext X
  exact SmoothSite.baseChange_unit_right f X
open SquareKit.SimplicialPresheaf.Kan in
/-- Triple coherence is inherited from the actual geometric pullback comparisons. -/
lemma triple (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) (F : Interval.Presheaf.{u,v} S) :
    (Kan.compIso (g ≫ f) h).hom.app F ≫ (Kan.left h).map ((Kan.compIso f g).hom.app F) =
      (Kan.congrIso (Category.assoc h g f).symm).hom.app F ≫
      (Kan.compIso f (h ≫ g)).hom.app F ≫ (Kan.compIso g h).hom.app ((Kan.left f).obj F) := by
  change indexMap (SmoothSite.baseChangeComp (g ≫ f) h).hom F ≫
      (compIsoObj (SmoothSite.baseChange (g ≫ f)) (SmoothSite.baseChange h) F).hom ≫
      (Kan.left h).map (indexMap (SmoothSite.baseChangeComp f g).hom F ≫
        (compIsoObj (SmoothSite.baseChange f) (SmoothSite.baseChange g) F).hom) =
    indexMap (SmoothSite.baseChangeCongr (Category.assoc h g f).symm).hom F ≫
      indexMap (SmoothSite.baseChangeComp f (h ≫ g)).hom F ≫
      (compIsoObj (SmoothSite.baseChange f) (SmoothSite.baseChange (h ≫ g)) F).hom ≫
      indexMap (SmoothSite.baseChangeComp g h).hom ((Kan.left f).obj F) ≫
      (compIsoObj (SmoothSite.baseChange g) (SmoothSite.baseChange h) ((Kan.left f).obj F)).hom
  rw [Functor.map_comp, ← indexMap_whiskerRight_assoc, ← indexMap_whiskerLeft_assoc]
  rw [← comp_triple]
  rw [← indexMap_comp_assoc, ← indexMap_comp_assoc, ← indexMap_comp_assoc]
  congr 2
  apply NatTrans.ext; funext X
  exact SmoothSite.baseChange_triple f g h X
open RelativeAffineLine

/-- Pairing into the native product commutes with arbitrary geometric base change. -/
lemma lift_baseChange (f : T ⟶ S) {X Y : SmoothSite S} (a : Y ⟶ X) (b : Γ(Y.left, ⊤)) :
    (SmoothSite.baseChange f).map (Interval.productLift a ((Interval.pointEquiv Y).symm b)) ≫
      (productBaseChangeIso f X).inv =
    Interval.productLift ((SmoothSite.baseChange f).map a)
      ((Interval.pointEquiv _).symm ((pullback.fst Y.hom f).appTop b)) := by
  rw [← cancel_mono (productBaseChangeIso f X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change _ = _ ≫ (productBaseChangeIso f X).hom.left ≫ _
    erw [productBaseChangeIso_fst f X]
    change _ = ofSection ((SmoothSite.baseChange f).map a).left
      (Interval.pointEquiv _ ((Interval.pointEquiv _).symm _)) ≫ map _
    rw [Equiv.apply_symm_apply, map_ofSection]
    simp [SmoothSite.baseChange, Interval.productLift, ofSection_naturality]
  · change _ = _ ≫ (productBaseChangeIso f X).hom.left ≫ _
    erw [productBaseChangeIso_snd f X]
    simp [SmoothSite.baseChange, Interval.productLift]
/-- The actual left-adjoint image of the geometric contraction, with its recovered codomain. -/
def contraction (f : T ⟶ S) (X : SmoothSite S) :
    (Kan.left.{u,v} f).obj (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I S) ⟶
      SquareKit.SimplicialPresheaf.repr (productObject ((SmoothSite.baseChange f).obj X)) :=
  (Kan.left f).map (Interval.geometricContraction X) ≫ (Kan.productIso f X).hom

lemma contraction_unit (f : T ⟶ S) (X : SmoothSite S) :
    SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f)
        (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I.{u,v} S) ≫
      Functor.whiskerLeft (SmoothSite.baseChange f).op (contraction f X) =
    Interval.geometricContraction X ≫ SquareKit.SimplicialPresheaf.Kan.reprUnit (SmoothSite.baseChange f) (productObject X) ≫
      Functor.whiskerLeft (SmoothSite.baseChange f).op (reprMap (productBaseChangeIso f X).inv) := by
  simp [contraction, AlgebraicGeometry.Motivic.Kan.productIso, AlgebraicGeometry.Motivic.Kan.reprIso, Functor.whiskerLeft_comp]
  rfl

lemma contraction_sections (f : T ⟶ S) (X Y : SmoothSite S) (a : Y ⟶ X)
    (b t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    (((contraction.{u,v} f X).app (op ((SmoothSite.baseChange f).obj Y))).app n)
      ((((SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f)
        (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I.{u,v} S)).app (op Y)).app n)
          (ULift.up (Interval.productLift a ((Interval.pointEquiv Y).symm b)),
            ULift.up ((Interval.pointEquiv Y).symm t))) =
    ULift.up (Interval.productLift ((SmoothSite.baseChange f).map a)
      ((Interval.pointEquiv _).symm ((pullback.fst Y.hom f).appTop b *
        (pullback.fst Y.hom f).appTop t))) := by
  have e := congrArg (fun k ↦ ((k.app (op Y)).app n)
    (ULift.up (Interval.productLift a ((Interval.pointEquiv Y).symm b)),
      ULift.up ((Interval.pointEquiv Y).symm t))) (contraction_unit.{u,v} f X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at e
  change _ = ULift.up ((SmoothSite.baseChange f).map
    ((((Interval.geometricContraction.{u,v} X).app (op Y)).app n)
      (ULift.up (Interval.productLift a ((Interval.pointEquiv Y).symm b)),
        ULift.up ((Interval.pointEquiv Y).symm t))).down ≫ (productBaseChangeIso f X).inv) at e
  erw [e, Interval.geometricContraction_sections, lift_baseChange]
  simp
lemma contraction_one (f : T ⟶ S) (X : SmoothSite S) :
    (Kan.left.{u,v} f).map (Interval.insert _ (Interval.one S)) ≫ contraction f X =
      (Kan.productIso f X).hom := by
  unfold contraction
  rw [← Category.assoc, ← Functor.map_comp, Interval.geometricContraction_one,
    CategoryTheory.Functor.map_id, Category.id_comp]
lemma contraction_zero (f : T ⟶ S) (X : SmoothSite S) :
    (Kan.left.{u,v} f).map (Interval.insert _ (Interval.zero S)) ≫ contraction f X =
      (Kan.left f).map ((Interval.productIso X).hom ≫ CartesianMonoidalCategory.fst _ _ ≫
        Interval.insert _ (Interval.zero S) ≫ (Interval.productIso X).inv) ≫
          (Kan.productIso f X).hom := by
  unfold contraction
  rw [← Category.assoc, ← Functor.map_comp, Interval.geometricContraction_zero]
lemma contraction_fixes_zero (f : T ⟶ S) (X : SmoothSite S) :
    (Kan.left.{u,v} f).map ((Interval.insert _ (Interval.zero S) ≫ (Interval.productIso X).inv) ▷ Interval.I S) ≫
      contraction f X =
    (Kan.left f).map (CartesianMonoidalCategory.fst _ _ ≫ Interval.insert _ (Interval.zero S) ≫
      (Interval.productIso X).inv) ≫ (Kan.productIso f X).hom := by
  unfold contraction
  rw [← Category.assoc, ← Functor.map_comp, Interval.geometricContraction_fixes_zero]
/-- Mapping the geometric product preserves its native section pairing. -/
lemma productMap_lift {X X' Y : SmoothSite S} (a : Y ⟶ X) (k : X ⟶ X') (b : Γ(Y.left, ⊤)) :
    Interval.productLift a ((Interval.pointEquiv Y).symm b) ≫ (productFunctor S).map k =
      Interval.productLift (a ≫ k) ((Interval.pointEquiv Y).symm b) := by
  apply MorphismProperty.Over.Hom.ext
  change ofSection a.left (Interval.pointEquiv Y ((Interval.pointEquiv Y).symm b)) ≫ map k.left = _
  rw [Equiv.apply_symm_apply, map_ofSection]
  simp [Interval.productLift]

/-- The contraction parameter domain is recovered using geometric product representables. -/
def parameterIso (f : T ⟶ S) (X : SmoothSite S) :
    (Kan.left.{u,v} f).obj (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I S) ≅
      SquareKit.SimplicialPresheaf.repr (productObject ((SmoothSite.baseChange f).obj X)) ⊗ Interval.I T :=
  (Kan.left f).mapIso (Interval.productIso (productObject X)).symm ≪≫
    Kan.productIso f (productObject X) ≪≫
    reprFunctor.mapIso ((productFunctor T).mapIso (productBaseChangeIso f X).symm) ≪≫
    Interval.productIso (productObject ((SmoothSite.baseChange f).obj X))

lemma parameter_unit (f : T ⟶ S) (X : SmoothSite S) :
    SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f)
        (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I.{u,v} S) ≫
      Functor.whiskerLeft (SmoothSite.baseChange f).op (parameterIso f X).hom =
    (Interval.productIso (productObject X)).inv ≫
      SquareKit.SimplicialPresheaf.Kan.reprUnit (SmoothSite.baseChange f) (productObject (productObject X)) ≫
      Functor.whiskerLeft (SmoothSite.baseChange f).op
        (reprMap (productBaseChangeIso f (productObject X)).inv ≫
          reprMap ((productFunctor T).map (productBaseChangeIso f X).inv) ≫
            (Interval.productIso (productObject ((SmoothSite.baseChange f).obj X))).hom) := by
  simp [parameterIso, AlgebraicGeometry.Motivic.Kan.productIso,
    AlgebraicGeometry.Motivic.Kan.reprIso, Functor.whiskerLeft_comp]
  rfl
lemma parameter_sections (f : T ⟶ S) (X Y : SmoothSite S)
    (r : Y ⟶ productObject X) (t : Γ(Y.left, ⊤)) (n : SimplexCategoryᵒᵖ) :
    ((((parameterIso.{u,v} f X).hom.app (op ((SmoothSite.baseChange f).obj Y))).app n)
      ((((SquareKit.SimplicialPresheaf.Kan.unit (SmoothSite.baseChange f)
        (SquareKit.SimplicialPresheaf.repr (productObject X) ⊗ Interval.I.{u,v} S)).app (op Y)).app n)
          (ULift.up r, ULift.up ((Interval.pointEquiv Y).symm t)))) =
    (ULift.up ((SmoothSite.baseChange f).map r ≫ (productBaseChangeIso f X).inv),
      ULift.up ((Interval.pointEquiv _).symm ((pullback.fst Y.hom f).appTop t))) := by
  have e := congrArg (fun k ↦ ((k.app (op Y)).app n)
    (ULift.up r, ULift.up ((Interval.pointEquiv Y).symm t))) (parameter_unit.{u,v} f X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at e
  change _ = (((Interval.productIso (productObject ((SmoothSite.baseChange f).obj X))).hom.app
    (op ((SmoothSite.baseChange f).obj Y))).app n)
      (ULift.up ((SmoothSite.baseChange f).map (Interval.productLift r ((Interval.pointEquiv Y).symm t)) ≫
        (productBaseChangeIso f (productObject X)).inv ≫
          (productFunctor T).map (productBaseChangeIso f X).inv)) at e
  erw [e, ← Category.assoc, AlgebraicGeometry.Motivic.Kan.lift_baseChange, productMap_lift]
  change (ULift.up (Interval.productLift _ _ ≫ Interval.productFst _),
    ULift.up (Interval.productLift _ _ ≫ Interval.productSnd _)) = _
  simp
/-- Recovery of the whole native contraction, proved by the Kan universal property. -/
lemma contraction_recovery (f : T ⟶ S) (X : SmoothSite S) :
    AlgebraicGeometry.Motivic.Kan.contraction.{u,v} f X =
      (parameterIso.{u,v} f X).hom ≫ Interval.geometricContraction.{u,v} ((SmoothSite.baseChange f).obj X) := by
  apply SquareKit.SimplicialPresheaf.Kan.hom_ext.{u+1,u,v} (SmoothSite.baseChange f)
  apply NatTrans.ext; funext Y
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext
  intro p
  obtain ⟨⟨r⟩, ⟨t⟩⟩ := p
  obtain ⟨t, rfl⟩ := (Interval.pointEquiv Y.unop).symm.surjective t
  have hr := Interval.productLift_eta r
  have hb := (Interval.pointEquiv Y.unop).symm_apply_apply (r ≫ Interval.productSnd X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
  rw [← hr, ← hb]
  conv_lhs =>
    erw [AlgebraicGeometry.Motivic.Kan.contraction_sections.{u,v} f X Y.unop
      (r ≫ Interval.productFst X) (Interval.pointEquiv Y.unop (r ≫ Interval.productSnd X)) t n]
  conv_rhs =>
    arg 2
    erw [parameter_sections.{u,v} f X Y.unop _ t n]
  erw [AlgebraicGeometry.Motivic.Kan.lift_baseChange]
  apply ULift.ext
  exact (Interval.geometricContraction_sections.{u,v} ((SmoothSite.baseChange f).obj X)
    ((SmoothSite.baseChange f).obj Y.unop) ((SmoothSite.baseChange f).map (r ≫ Interval.productFst X))
    ((pullback.fst Y.unop.hom f).appTop (Interval.pointEquiv Y.unop (r ≫ Interval.productSnd X)))
    ((pullback.fst Y.unop.hom f).appTop t) n).symm

end AlgebraicGeometry.Motivic.Kan

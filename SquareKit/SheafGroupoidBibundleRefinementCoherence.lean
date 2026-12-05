import SquareKit.SheafGroupoidBibundlePseudofunctor

/-! Actual refinement comparisons transport tensor maps and cancellation isomorphisms coherently. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bibundle.RefinementCoherence
open CategoryTheory Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
  {X Y Z U V : B} {S : X ⟶ Y} {R : Y ⟶ Z} {T : X ⟶ Z}
  {E : Z ⟶ U} {P : U ⟶ V} {F : Z ⟶ V}
  {E' : Y ⟶ U} {F' : Y ⟶ V} {E'' : X ⟶ U} {F'' : X ⟶ V}

/-- Transport a cancellation comparison through specified source and target comparisons. -/
def pullbackComparison (j : R ≫ E ≅ E') (k : R ≫ F ≅ F') (c : E ≫ P ≅ F) : E' ≫ P ≅ F' :=
  whiskerRightIso j.symm P ≪≫ Bicategory.associator R E P ≪≫ whiskerLeftIso R c ≪≫ k

/-- Coherent source and target comparisons induce coherent cancellation comparisons. -/
theorem pullbackComparison_comp (q : S ≫ R ≅ T)
    (j : R ≫ E ≅ E') (k : R ≫ F ≅ F') (c : E ≫ P ≅ F)
    (j' : S ≫ E' ≅ E'') (k' : S ≫ F' ≅ F'')
    (jd : T ≫ E ≅ E'') (kd : T ≫ F ≅ F'')
    (hj : whiskerRightIso q E ≪≫ jd = Bicategory.associator S R E ≪≫ whiskerLeftIso S j ≪≫ j')
    (hk : whiskerRightIso q F ≪≫ kd = Bicategory.associator S R F ≪≫ whiskerLeftIso S k ≪≫ k') :
    pullbackComparison jd kd c = pullbackComparison j' k' (pullbackComparison j k c) := by
  have hj' : jd = (whiskerRightIso q E).symm ≪≫ Bicategory.associator S R E ≪≫ whiskerLeftIso S j ≪≫ j' := by
    apply Iso.ext
    exact (Iso.eq_inv_comp (whiskerRightIso q E)).2 (congrArg Iso.hom hj)
  have hk' : kd = (whiskerRightIso q F).symm ≪≫ Bicategory.associator S R F ≪≫ whiskerLeftIso S k ≪≫ k' := by
    apply Iso.ext
    exact (Iso.eq_inv_comp (whiskerRightIso q F)).2 (congrArg Iso.hom hk)
  rw [hj', hk']
  apply Iso.ext
  simp only [pullbackComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc q.hom E P]
  rw [← whisker_exchange_assoc q.hom c.hom]
  simp only [hom_inv_whiskerRight_assoc]
  rw [associator_naturality_right_assoc S R c.hom]
  bicategory

/-- Conjugating a map commutes with a functor and compatible chosen comparison isomorphisms. -/
theorem functor_conjugate {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X X' Y Y' : C} {P Q Z Z' : D}
    (c : X ≅ Y) (d : X' ≅ Y') (a : Y ≅ Y') (b : Z ≅ Z')
    (k : F.obj Y ≅ Z) (l : F.obj Y' ≅ Z')
    (n : P ≅ F.obj X) (n' : Q ≅ F.obj X')
    (ha : F.mapIso a ≪≫ l = k ≪≫ b) :
    n ≪≫ F.mapIso (c ≪≫ a ≪≫ d.symm) ≪≫ n'.symm =
      (n ≪≫ F.mapIso c ≪≫ k) ≪≫ b ≪≫ (n' ≪≫ F.mapIso d ≪≫ l).symm := by
  have hma : F.map a.hom = k.hom ≫ b.hom ≫ l.inv := by
    have hh := congrArg Iso.hom ha
    have hm := (Iso.eq_comp_inv l).2 hh
    exact hm.trans (Category.assoc k.hom b.hom l.inv)
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rw [hma]
  simp only [Category.assoc]

end SquareKit.SheafGroupoid.Bibundle.RefinementCoherence

namespace SquareKit.SheafGroupoid.Bibundle
open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B G H : Operations J} [A.Laws] [B.Laws] [G.Laws] [H.Laws]

/-- Pull an actual cancellation isomorphism through chosen bibundle comparisons. -/
def pullbackCancellation {R : Bibundle A B} {E : Bibundle B G} {P : Bibundle G H}
    {F : Bibundle B H} {E' : Bibundle A G} {F' : Bibundle A H}
    (j : tensor R E ≅ E') (k : tensor R F ≅ F') (c : tensor E P ≅ F) : tensor E' P ≅ F' :=
  tensorIso j.symm (Iso.refl P) ≪≫ Bibundle.associator R E P ≪≫ tensorIso (Iso.refl R) c ≪≫ k

/-- Actual tensor coherence transports cancellation through two successive comparisons. -/
theorem pullbackCancellation_comp {D : Operations J} [D.Laws]
    {S : Bibundle D A} {R : Bibundle A B} {T : Bibundle D B}
    {E : Bibundle B G} {P : Bibundle G H} {F : Bibundle B H}
    {E' : Bibundle A G} {F' : Bibundle A H} {E'' : Bibundle D G} {F'' : Bibundle D H}
    (q : tensor S R ≅ T) (j : tensor R E ≅ E') (k : tensor R F ≅ F') (c : tensor E P ≅ F)
    (j' : tensor S E' ≅ E'') (k' : tensor S F' ≅ F'')
    (jd : tensor T E ≅ E'') (kd : tensor T F ≅ F'')
    (hj : tensorIso q (Iso.refl E) ≪≫ jd = Bibundle.associator S R E ≪≫ tensorIso (Iso.refl S) j ≪≫ j')
    (hk : tensorIso q (Iso.refl F) ≪≫ kd = Bibundle.associator S R F ≪≫ tensorIso (Iso.refl S) k ≪≫ k') :
    pullbackCancellation jd kd c = pullbackCancellation j' k' (pullbackCancellation j k c) := by
  have h := RefinementCoherence.pullbackComparison_comp
    (B := SheafGroupoid J) (X := ⟨D, inferInstance⟩) (Y := ⟨A, inferInstance⟩)
    (Z := ⟨B, inferInstance⟩) (U := ⟨G, inferInstance⟩) (V := ⟨H, inferInstance⟩)
    (S := S) (R := R) (T := T) (E := E) (P := P) (F := F)
    (E' := E') (F' := F') (E'' := E'') (F'' := F'') q j k c j' k' jd kd
      (by apply Iso.ext; have hh := congrArg Iso.hom hj; exact hh)
      (by apply Iso.ext; have hh := congrArg Iso.hom hk; exact hh)
  apply Iso.ext
  have hh := congrArg Iso.hom h
  exact hh

/-- An actual comparison of cover composites induces a natural pullback comparison on all bibundles. -/
def pullbackRefinementNatIso (R : Bibundle A B) (E : Bibundle B G) (E' : Bibundle A G)
    (j : tensor R E ≅ E') :
    TensorMaps.tensorLeftFunctor (K := H) E' ≅
      TensorMaps.tensorLeftFunctor (K := H) E ⋙ TensorMaps.tensorLeftFunctor R :=
  (precomposing (⟨A, inferInstance⟩ : SheafGroupoid J) ⟨G, inferInstance⟩ ⟨H, inferInstance⟩).mapIso j.symm ≪≫
    associatorNatIsoRight
      (show (⟨A, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨B, inferInstance⟩ from R)
      (show (⟨B, inferInstance⟩ : SheafGroupoid J) ⟶ ⟨G, inferInstance⟩ from E)
      ⟨H, inferInstance⟩

/-- Components retain the supplied cover comparison and the actual tensor associator. -/
theorem pullbackRefinementNatIso_app (R : Bibundle A B) (E : Bibundle B G) (E' : Bibundle A G)
    (j : tensor R E ≅ E') (P : Bibundle G H) :
    (pullbackRefinementNatIso R E E' j).app P =
      tensorIso j.symm (Iso.refl P) ≪≫ Bibundle.associator R E P := by
  apply Iso.ext
  rfl

/-- The categorical tensor functor retains the existing chosen tensor isomorphism. -/
theorem tensorLeftFunctor_mapIso (R : Bibundle A B) {P Q : Bibundle B H} (i : P ≅ Q) :
    (TensorMaps.tensorLeftFunctor R).mapIso i = tensorIso (Iso.refl R) i := by
  apply Iso.ext
  rfl

/-- A compatible refined transformation identifies the actual conjugated pullback map. -/
theorem pullbackCancellation_conjugate (R : Bibundle A B) (E : Bibundle B G) (E' : Bibundle A G)
    (j : tensor R E ≅ E') {P Q : Bibundle G H} {F F' : Bibundle B H} {V W : Bibundle A H}
    (c : tensor E P ≅ F) (d : tensor E Q ≅ F') (a : F ≅ F') (b : V ≅ W)
    (k : tensor R F ≅ V) (l : tensor R F' ≅ W)
    (ha : tensorIso (Iso.refl R) a ≪≫ l = k ≪≫ b) :
    (pullbackRefinementNatIso R E E' j).app P ≪≫
      tensorIso (Iso.refl R) (c ≪≫ a ≪≫ d.symm) ≪≫
      ((pullbackRefinementNatIso R E E' j).app Q).symm =
    pullbackCancellation j k c ≪≫ b ≪≫ (pullbackCancellation j l d).symm := by
  have h := RefinementCoherence.functor_conjugate (TensorMaps.tensorLeftFunctor R) c d a b k l
    ((pullbackRefinementNatIso R E E' j).app P) ((pullbackRefinementNatIso R E E' j).app Q)
    (by rw [tensorLeftFunctor_mapIso]; exact ha)
  simp only [tensorLeftFunctor_mapIso, pullbackRefinementNatIso_app] at h
  simpa only [pullbackCancellation, pullbackRefinementNatIso_app, Iso.trans_assoc] using h

/-- Further cover pullback preserves every supplied map, with the chosen comparison retained. -/
theorem pullbackRefinement_map (R : Bibundle A B) (E : Bibundle B G) (E' : Bibundle A G)
    (j : tensor R E ≅ E') {P Q : Bibundle G H} (f : P ⟶ Q) :
    Bibundle.map (𝟙 E') f = (pullbackRefinementNatIso R E E' j).hom.app P ≫
      Bibundle.map (𝟙 R) (Bibundle.map (𝟙 E) f) ≫
        (pullbackRefinementNatIso R E E' j).inv.app Q := by
  have h := (Iso.eq_comp_inv ((pullbackRefinementNatIso R E E' j).app Q)).2
    ((pullbackRefinementNatIso R E E' j).hom.naturality f)
  change Bibundle.map (𝟙 E') f =
    ((pullbackRefinementNatIso R E E' j).hom.app P ≫
      Bibundle.map (𝟙 R) (Bibundle.map (𝟙 E) f)) ≫
        (pullbackRefinementNatIso R E E' j).inv.app Q at h
  simpa only [Category.assoc] using h

/-- Functor-bibundle modification preserves the actual composite isomorphism. -/
theorem functorBibundleModification_trans
    {F E D : G.pseudofunctor ⟶ H.pseudofunctor} (i : F ≅ E) (j : E ≅ D) :
    functorBibundleModification (i ≪≫ j) =
      functorBibundleModification i ≪≫ functorBibundleModification j := by
  apply Iso.ext
  exact functorBibundleFunctor.map_comp i.hom j.hom

/-- Functor-bibundle comparison retains every isomorphism under precomposition. -/
theorem functorBibundleModification_precomp
    (F : G.pseudofunctor ⟶ H.pseudofunctor)
    {E E' : H.pseudofunctor ⟶ A.pseudofunctor} (i : E ≅ E') :
    tensorIso (Iso.refl (functorBibundle F)) (functorBibundleModification i) ≪≫
      functorBibundleComp F E' =
    functorBibundleComp F E ≪≫ functorBibundleModification (whiskerLeftIso F i) := by
  apply Iso.ext
  exact functorBibundleComp_right_naturality F i.hom

end SquareKit.SheafGroupoid.Bibundle


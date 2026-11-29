import SquareKit.OriginalSiteStackification
import SquareKit.EquivalenceSquare
import SquareKit.Internal.PseudofunctorCoherence

/-! Full strong-transformation and modification reflection for original-site completion. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true

namespace SquareKit.OriginalSiteStackification
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
universe u v r w
variable {C : Type u} [Category.{v} C]
variable {F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}
variable (J : GrothendieckTopology C) [F.IsPrestack J] [T.IsPrestack J]
variable (θ : F ⟶ T) {X : C}

/-- Apply a strong transformation to the entire chosen descent datum. -/
abbrev mapPresentationObj (A : Presentation F J X) : Presentation T J X :=
  ⟨A.sieve, A.covering,
    (StackDescentTransformation.map θ (fun i : A.sieve.arrows.category => i.obj.hom)).obj A.datum⟩

/-- A mapped presentation retains every original descent arrow. -/
def mapPresentationArrow {A B : Presentation F J X} (f : A ⟶ B) :
    mapPresentationObj J θ A ⟶ mapPresentationObj J θ B :=
  (StackDescentTransformation.map θ
    (fun i : (A.sieve ⊓ B.sieve).arrows.category => i.obj.hom)).map f

@[simp] theorem observe_mapPresentationArrow {A B : Presentation F J X} (f : A ⟶ B)
    {Q : Sieve X} (hA : Q ≤ A.sieve) (hB : Q ≤ B.sieve) :
    Presentation.observe (mapPresentationArrow J θ f) hA hB =
      (StackDescentTransformation.map θ (fun i : Q.arrows.category => i.obj.hom)).map
        (Presentation.observe f hA hB) := rfl

/-- Strong transformations act functorially on completed fibers. -/
def mapPresentation : Presentation F J X ⥤ Presentation T J X where
  obj := mapPresentationObj J θ
  map := mapPresentationArrow J θ
  map_id A := by
    apply Presentation.observe_injective (F := T) (A := mapPresentationObj J θ A)
      (B := mapPresentationObj J θ A) A.covering (le_refl _) (le_refl _)
    dsimp only
    erw [observe_mapPresentationArrow, Presentation.observe_id, CategoryTheory.Functor.map_id,
      Presentation.observe_id]
    rfl
  map_comp {A B D} f g := by
    let Q := (A.sieve ⊓ D.sieve) ⊓ B.sieve
    have hA : Q ≤ A.sieve := inf_le_left.trans inf_le_left
    have hB : Q ≤ B.sieve := inf_le_right
    have hD : Q ≤ D.sieve := inf_le_left.trans inf_le_right
    apply Presentation.observe_injective (F := T) (A := mapPresentationObj J θ A)
      (B := mapPresentationObj J θ D)
      (J.intersection_covering (J.intersection_covering A.covering D.covering) B.covering) hA hD
    dsimp only
    erw [observe_mapPresentationArrow,
      Presentation.observe_comp A B D f g hA hB hD, Functor.map_comp,
      Presentation.observe_comp (mapPresentationObj J θ A) (mapPresentationObj J θ B)
        (mapPresentationObj J θ D) _ _ hA hB hD,
      observe_mapPresentationArrow, observe_mapPresentationArrow]
    rfl

/-- Mapping descent presentations commutes strictly with selection along a base arrow. -/
theorem mapPresentation_pull {Y : C} (k : Y ⟶ X) :
    mapPresentation J θ ⋙ Presentation.restriction k =
      Presentation.restriction k ⋙ mapPresentation J θ := by
  apply Functor.hext
  · intro A
    rfl
  · intro A B f
    rfl

/-- The mapped fibers form a natural transformation of the strict presentation functors. -/
def mapPresentationNat : presentationFunctor F J ⟶ presentationFunctor T J where
  app X := (mapPresentation J θ (X := X.unop)).toCatHom
  naturality {X Y} k := by
    apply Cat.Hom.ext
    exact (mapPresentation_pull J θ k.unop).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Completion acts on actual strong transformations. -/
def mapCompletion : presentationPseudofunctor F J ⟶ presentationPseudofunctor T J where
  app X := (mapPresentation J θ (X := X.as.unop)).toCatHom
  naturality k := eqToIso ((mapPresentationNat J θ).naturality k.as)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    ext A
    simp
  naturality_id X := by
    ext A
    simp [presentationPseudofunctor, Functor.toPseudofunctor']
  naturality_comp f g := by
    cases f
    cases g
    ext A
    simp only [presentationPseudofunctor, Functor.toPseudofunctor']
    simp
    erw [Category.comp_id, Category.comp_id]

/-- A modification acts on every local object of a presentation. -/
def mapModificationObj {θ ψ : F ⟶ T} (Γ : θ ⟶ ψ) (A : Presentation F J X) :
    mapPresentationObj J θ A ⟶ mapPresentationObj J ψ A :=
  (Data.restrict T (inf_le_left : A.sieve ⊓ A.sieve ≤ A.sieve)).map
    (StackDescentTransformation.modificationMap
      (fun i : A.sieve.arrows.category => i.obj.hom) Γ.as A.datum)

/-- The local modification components are natural in all completed arrows. -/
def mapPresentationModification {θ ψ : F ⟶ T} (Γ : θ ⟶ ψ) :
    mapPresentation J θ (X := X) ⟶ mapPresentation J ψ where
  app := mapModificationObj J Γ
  naturality {A B} f := by
    apply Presentation.observe_injective (F := T)
      (A := mapPresentationObj J θ A) (B := mapPresentationObj J ψ B)
      (J.intersection_covering A.covering B.covering) inf_le_left inf_le_right
    dsimp only [mapPresentation]
    erw [Presentation.observe_comp (mapPresentationObj J θ A) (mapPresentationObj J θ B)
      (mapPresentationObj J ψ B) _ _ inf_le_left inf_le_right inf_le_right,
      Presentation.observe_comp (mapPresentationObj J θ A) (mapPresentationObj J ψ A)
      (mapPresentationObj J ψ B) _ _ inf_le_left inf_le_left inf_le_right]
    ext i
    exact (Γ.as.app (.mk (op i.obj.left))).toNatTrans.naturality (f.hom i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Completion acts on full native modifications, including noninvertible ones. -/
def mapCompletionModification {θ ψ : F ⟶ T} (Γ : θ ⟶ ψ) :
    mapCompletion J θ ⟶ mapCompletion J ψ :=
  ⟨{ app X := (mapPresentationModification J Γ (X := X.as.unop)).toCatHom₂
     naturality {X Y} k := by
       cases k
       ext A
       simp only [mapCompletion, Cat.whiskerLeft_app, Cat.whiskerRight_app,
         Cat.Hom₂.comp_app]
       change _ ≫ (𝟙 _) = (𝟙 _) ≫ _
       simp only [Category.comp_id, Category.id_comp]
       rfl }⟩

/-- Completion preserves the full category of strong transformations and modifications. -/
def mappingFunctor : (F ⟶ T) ⥤ (presentationPseudofunctor F J ⟶ presentationPseudofunctor T J) where
  obj := mapCompletion J
  map := mapCompletionModification J
  map_id θ := by ext X A; rfl
  map_comp {α β γ} Γ Δ := by
    ext X A
    apply Presentation.observe_injective (F := T)
      (A := mapPresentationObj J α A) (B := mapPresentationObj J γ A)
      ((A : Presentation F J X.as.unop).covering) (le_refl _) (le_refl _)
    dsimp only
    change Presentation.observe (mapModificationObj J (Γ ≫ Δ) A) _ _ =
      Presentation.observe (@CategoryStruct.comp (Presentation T J X.as.unop) _
        (mapPresentationObj J α A) (mapPresentationObj J β A) (mapPresentationObj J γ A)
        (mapModificationObj J Γ A) (mapModificationObj J Δ A)) _ _
    erw [Presentation.observe_comp (mapPresentationObj J α A) (mapPresentationObj J β A)
      (mapPresentationObj J γ A) _ _ (le_refl _) (le_refl _) (le_refl _)]
    ext i
    rfl

/-- If the input is already a stack, its actual unit is an equivalence on every fiber. -/
def alreadyStackEquivalence
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) [F.IsStack J] (X : C) :
    F.obj (.mk (op X)) ≌ Presentation F J X := by
  letI := (unitFullyFaithful F J (X := X)).full
  letI := (unitFullyFaithful F J (X := X)).faithful
  letI : (unitFunctor F J (X := X)).EssSurj := ⟨fun A => by
    let f := fun i : A.sieve.arrows.category => i.obj.hom
    have := F.isEquivalence_toDescentData (J := J) f
      (by simpa only [f, Sieve.ofArrows_category] using A.covering)
    let E := (F.toDescentData f).asEquivalence
    refine ⟨E.inverse.obj A.datum, ⟨?_⟩⟩
    exact Presentation.isoOfData _ A A.covering le_top (le_refl _) (E.counitIso.app A.datum)⟩
  letI : (unitFunctor F J (X := X)).IsEquivalence := {}
  exact (unitFunctor F J (X := X)).asEquivalence

/-- The actual unit is natural in the input strong transformation. -/
def mapUnitObjIso (a : F.obj (.mk (op X))) :
    mapPresentationObj J θ (unitObj F J a) ≅
      unitObj T J ((θ.app (.mk (op X))).toFunctor.obj a) :=
  Presentation.isoOfData _ _ (J.top_mem X) le_rfl le_rfl
    (StackDescentTransformation.canonicalObjIso θ
      (fun i : (⊤ : Sieve X).arrows.category => i.obj.hom) a)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Naturality of the unit comparison for every fiber arrow. -/
def mapUnitIso : unitFunctor F J (X := X) ⋙ mapPresentation J θ ≅
    (θ.app (.mk (op X))).toFunctor ⋙ unitFunctor T J (X := X) :=
  NatIso.ofComponents (mapUnitObjIso J θ) (by
    intro a b f
    apply Presentation.observe_injective (F := T)
      (A := mapPresentationObj J θ (unitObj F J a))
      (B := unitObj T J ((θ.app (.mk (op X))).toFunctor.obj b))
      (J.top_mem X) le_rfl le_rfl
    dsimp only [Functor.comp_map, mapPresentation, unitFunctor]
    erw [Presentation.observe_comp (mapPresentationObj J θ (unitObj F J a))
      (mapPresentationObj J θ (unitObj F J b))
      (unitObj T J ((θ.app (.mk (op X))).toFunctor.obj b)) _ _ le_rfl le_rfl le_rfl,
      Presentation.observe_comp (mapPresentationObj J θ (unitObj F J a))
      (unitObj T J ((θ.app (.mk (op X))).toFunctor.obj a))
      (unitObj T J ((θ.app (.mk (op X))).toFunctor.obj b)) _ _ le_rfl le_rfl le_rfl]
    simp only [mapUnitObjIso, Presentation.isoOfData, Presentation.observe_liftHom]
    ext i
    exact (θ.naturality i.obj.hom.op.toLoc).hom.toNatTrans.naturality f)

omit [F.IsPrestack J] in
/-- Every refined component is the input transformation's actual comparison. -/
theorem mapUnitObjIso_hom_component (a : F.obj (.mk (op X)))
    {Q : Sieve X} (i : Q.arrows.category) :
    (Presentation.observe (mapUnitObjIso J θ a).hom (le_top : Q ≤ ⊤) le_top).hom i =
      (θ.naturality i.obj.hom.op.toLoc).hom.toNatTrans.app a := by
  have h := Presentation.observe_liftHom_refine
    (mapPresentationObj J θ (unitObj F J a))
    (unitObj T J ((θ.app (.mk (op X))).toFunctor.obj a))
    (J.top_mem X) le_rfl le_rfl (le_top : Q ≤ ⊤)
    (StackDescentTransformation.canonicalObjIso θ
      (fun j : (⊤ : Sieve X).arrows.category => j.obj.hom) a).hom
  exact congrArg (fun φ => φ.hom i) h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The natural unit comparison preserves substitution, with both original compositors. -/
theorem mapUnitIso_substitution {Y : C} (k : Y ⟶ X) (a : F.obj (.mk (op X))) :
    (mapPresentation J θ).map (unitComparisonObj F J k a).hom ≫
      (mapUnitObjIso J θ ((F.map k.op.toLoc).toFunctor.obj a)).hom ≫
      unitMap T J ((θ.naturality k.op.toLoc).hom.toNatTrans.app a) =
    (Presentation.restriction k).map (mapUnitObjIso J θ a).hom ≫
      (unitComparisonObj T J k ((θ.app (.mk (op X))).toFunctor.obj a)).hom := by
  let A := mapPresentationObj J θ (Presentation.pullObj (unitObj F J a) k)
  let B := mapPresentationObj J θ (unitObj F J ((F.map k.op.toLoc).toFunctor.obj a))
  let D := unitObj T J ((θ.app (.mk (op Y))).toFunctor.obj
    ((F.map k.op.toLoc).toFunctor.obj a))
  let E := unitObj T J ((T.map k.op.toLoc).toFunctor.obj
    ((θ.app (.mk (op X))).toFunctor.obj a))
  let R := Presentation.pullObj (unitObj T J ((θ.app (.mk (op X))).toFunctor.obj a)) k
  let Q := (⊤ : Sieve X).pullback k
  apply Presentation.observe_injective (F := T) (A := A) (B := E)
    (J.pullback_stable k (J.top_mem X)) (le_refl Q) le_top
  dsimp only
  erw [Presentation.observe_comp A B E _ _ (le_refl Q) le_top le_top,
    Presentation.observe_comp B D E _ _ le_top le_top le_top,
    Presentation.observe_comp A R E _ _ (le_refl Q) (le_refl Q) le_top]
  ext i
  change _ ≫ _ ≫ _ = _ ≫ _
  simp only [mapPresentation, observe_mapPresentationArrow]
  dsimp only [StackDescentTransformation.map, StackDescentTransformation.mapMap]
  erw [unitComparison_hom_component F J k a (le_refl Q) i,
    mapUnitObjIso_hom_component J θ _ i,
    unitComparison_hom_component T J k _ (le_refl Q) i]
  have hr := mapUnitObjIso_hom_component J θ a (Data.pullIndex k i)
  change (Presentation.observe ((Presentation.restriction k).map
    (mapUnitObjIso J θ a).hom) (le_refl Q) (le_refl Q)).hom i =
    (θ.naturality (i.obj.hom ≫ k).op.toLoc).hom.toNatTrans.app a at hr
  rw [hr]
  exact (StackDescentTransformation.comparison_comp_hom θ k i.obj.hom
    (i.obj.hom ≫ k) rfl a).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The chosen local presentations commute with arbitrary base substitution. -/
theorem localUnitIso_pullObj {Y : C} (A : Presentation F J X) (k : Y ⟶ X)
    (j : (A.sieve.pullback k).arrows.category) :
    (localUnitIso F J (Presentation.pullObj A k) j).hom ≫
      eqToHom (Presentation.pullObj_comp A k j.obj.hom) =
    (localUnitIso F J A (Data.pullIndex k j)).hom := by
  let Q := A.sieve.pullback (j.obj.hom ≫ k)
  have hm : Q ≤ (A.sieve.pullback k).pullback j.obj.hom := by
    simp only [Q, Sieve.pullback_comp]
    exact le_rfl
  apply Presentation.observe_injective (F := F)
    (A := unitObj F J (A.datum.obj (Data.pullIndex k j)))
    (B := Presentation.pullObj A (j.obj.hom ≫ k))
    (J.pullback_stable (j.obj.hom ≫ k) A.covering) le_top (le_refl Q)
  dsimp only
  erw [Presentation.observe_comp (unitObj F J (A.datum.obj (Data.pullIndex k j)))
    (Presentation.pullObj (Presentation.pullObj A k) j.obj.hom)
    (Presentation.pullObj A (j.obj.hom ≫ k)) _ _ le_top hm (le_refl Q),
    Presentation.observe_eqToHom]
  ext i
  dsimp only [Pseudofunctor.DescentData.comp_hom]
  erw [localUnitIso_hom_component F J (Presentation.pullObj A k) j hm i,
    localUnitIso_hom_component F J A (Data.pullIndex k j) (le_refl Q) i,
    Data.eqToHom_hom]
  apply eq_of_heq
  apply (comp_eqToHom_heq_iff _ _ _).2
  simp only [Data.localIso_hom]
  dsimp only [Presentation.pullObj, Data.pull]
  congr! 2
  all_goals try { congr! 1; apply ObjectProperty.FullSubcategory.ext; dsimp; simp only [Category.assoc] }
  · exact Category.assoc _ _ _
  · apply ObjectProperty.FullSubcategory.ext
    dsimp
    simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A fully faithful input comparison remains fully faithful on presentation fibers. -/
def mapPresentationFullyFaithful
    (hθ : ∀ X : C, (StackDescentTransformation.component θ X).FullyFaithful) :
    (mapPresentation J θ (X := X)).FullyFaithful where
  preimage {A B} f := (StackDescentTransformation.mapFullyFaithful θ hθ
    (f := fun i : (A.sieve ⊓ B.sieve).arrows.category => i.obj.hom)).preimage f
  map_preimage {A B} f := (StackDescentTransformation.mapFullyFaithful θ hθ
    (f := fun i : (A.sieve ⊓ B.sieve).arrows.category => i.obj.hom)).map_preimage
      (X := (Data.restrict F (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve)).obj A.datum)
      (Y := (Data.restrict F (inf_le_right : A.sieve ⊓ B.sieve ≤ B.sieve)).obj B.datum) f
  preimage_map {A B} f := (StackDescentTransformation.mapFullyFaithful θ hθ
    (f := fun i : (A.sieve ⊓ B.sieve).arrows.category => i.obj.hom)).preimage_map f

section CommonUnit
variable {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}}
variable [P.IsPrestack J] [Q.IsPrestack J] (α : P ⟶ Q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Naturality of the actual completion unit as a full modification isomorphism. -/
def mapUnit : unit.{u,v,r,w} J P ≫ mapCompletion J α ≅ α ≫ unit.{u,v,r,w} J Q :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (mapUnitIso J α (X := X.as.unop))) (by
      intro X Y f
      cases f
      rename_i f
      ext a
      have h := mapUnitIso_substitution J α f.unop a
      have he := congrArg (fun z =>
        (mapPresentation J α).map (unitComparisonObj P J f.unop a).inv ≫ z ≫
          (unitComparisonObj Q J f.unop ((α.app X).toFunctor.obj a)).inv) h
      dsimp
      simpa [unit, mapCompletion, mapUnitIso, Cat.Hom.isoMk,
        Category.assoc, ← Functor.map_comp] using! he)

end CommonUnit

section Recovery
variable (S : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [S.IsStack J]

/-- Inverse fiber equivalences respect arbitrary restriction through the actual unit square. -/
def recoveryComparison {X Y : C} (k : Y ⟶ X) :
    Presentation.restriction (F := S) (J := J) k ⋙ (alreadyStackEquivalence J S Y).inverse ≅
      (alreadyStackEquivalence J S X).inverse ⋙ (S.map k.op.toLoc).toFunctor :=
  inverseSquareAcross (alreadyStackEquivalence J S X) (alreadyStackEquivalence J S Y)
    (Presentation.restriction k) (S.map k.op.toLoc).toFunctor (unitComparison S J k)

private theorem inverseSquareIdentity {A D : Type*} [Category A] [Category D]
    (E : A ≌ D) (R : D ⥤ D) (L : A ⥤ A) (i : E.functor ⋙ R ≅ L ⋙ E.functor)
    (r : R ≅ 𝟭 D) (l : L ≅ 𝟭 A)
    (hi : ∀ a, i.hom.app a ≫ E.functor.map (l.hom.app a) = r.hom.app (E.functor.obj a))
    (d : D) :
    (inverseSquareAcross E E R L i).hom.app d ≫ l.hom.app (E.inverse.obj d) =
      E.inverse.map (r.hom.app d) := by
  apply E.functor.map_injective
  apply (cancel_epi (E.counitIso.inv.app (R.obj d))).mp
  rw [Functor.map_comp, inverseSquareAcross_spec_assoc, hi]
  have hn := E.counitIso.inv.naturality (r.hom.app d)
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [← hn]
  exact r.hom.naturality (E.counitIso.inv.app d)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse comparison has the required identity coherence. -/
theorem recoveryComparison_id (X : C) (A : Presentation S J X) :
    (recoveryComparison.{u,v,r,w} J S (𝟙 X)).hom.app A ≫
      (S.mapId (.mk (op X))).hom.toNatTrans.app ((alreadyStackEquivalence J S X).inverse.obj A) =
    (alreadyStackEquivalence J S X).inverse.map (eqToHom (Presentation.pullObj_id A)) := by
  have hi (a : S.obj (.mk (op X))) :
      (unitComparisonObj S J (𝟙 X) a).hom ≫
        unitMap S J ((S.mapId (.mk (op X))).hom.toNatTrans.app a) =
      eqToHom (Presentation.pullObj_id (unitObj S J a)) := by
    rw [← unitComparison_id]
    simp
  simpa [recoveryComparison] using!
    (inverseSquareIdentity (alreadyStackEquivalence J S X) (Presentation.restriction (𝟙 X))
      (S.map (𝟙 X).op.toLoc).toFunctor (unitComparison S J (𝟙 X))
      (eqToIso Presentation.restriction_id) (Cat.Hom.toNatIso (S.mapId (.mk (op X))))
      (fun a => by simpa using! hi a) A)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse comparison preserves the original compositor. -/
theorem recoveryComparison_comp {X Y Z : C} (k : Y ⟶ X) (l : Z ⟶ Y)
    (A : Presentation S J X) :
    (recoveryComparison.{u,v,r,w} J S l).hom.app ((Presentation.restriction k).obj A) ≫
      (S.map l.op.toLoc).toFunctor.map ((recoveryComparison.{u,v,r,w} J S k).hom.app A) ≫
      (S.mapComp k.op.toLoc l.op.toLoc).inv.toNatTrans.app
        ((alreadyStackEquivalence J S X).inverse.obj A) =
    (alreadyStackEquivalence J S Z).inverse.map (eqToHom (Presentation.pullObj_comp A k l)) ≫
      (recoveryComparison.{u,v,r,w} J S (l ≫ k)).hom.app A := by
  have hi (a : S.obj (.mk (op X))) :
      (Presentation.restriction l).map ((unitComparison S J k).hom.app a) ≫
        (unitComparison S J l).hom.app ((S.map k.op.toLoc).toFunctor.obj a) ≫
        unitMap S J ((S.mapComp k.op.toLoc l.op.toLoc).inv.toNatTrans.app a) =
      eqToHom (Presentation.pullObj_comp (unitObj S J a) k l) ≫
        (unitComparison S J (l ≫ k)).hom.app a := by
    have h := (unit.{u,v,r,w} J S).naturality_comp_inv_app k.op.toLoc l.op.toLoc a
    have he := congrArg (fun z =>
      eqToHom (Presentation.pullObj_comp (unitObj S J a) k l) ≫ z) h
    simpa [unit, unitComparison, presentationPseudofunctor, presentationFunctor,
      Functor.toPseudofunctor', Category.assoc] using! he.symm
  simpa [recoveryComparison] using! (inverseSquareAcross_comp
    (alreadyStackEquivalence J S X) (alreadyStackEquivalence J S Y) (alreadyStackEquivalence J S Z)
    (Presentation.restriction k) (Presentation.restriction l) (Presentation.restriction (l ≫ k))
    (S.map k.op.toLoc).toFunctor (S.map l.op.toLoc).toFunctor (S.map (l ≫ k).op.toLoc).toFunctor
    (unitComparison S J k) (unitComparison S J l) (unitComparison S J (l ≫ k))
    (eqToIso (Presentation.restriction_comp (F := S) (J := J) k l))
    (Cat.Hom.toNatIso (S.mapComp k.op.toLoc l.op.toLoc)).symm
    (fun a => by simpa using! hi a) A)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An already-effective target recovers its objects, arrows and substitution from completion. -/
def recovery : presentationPseudofunctor S J ⟶ S where
  app X := (alreadyStackEquivalence J S X.as.unop).inverse.toCatHom
  naturality k := Cat.Hom.isoMk (recoveryComparison.{u,v,r,w} J S k.as.unop)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    ext A
    simp
  naturality_id X := by
    ext A
    simpa [presentationPseudofunctor, presentationFunctor, Functor.toPseudofunctor',
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.eqToHom_app,
      eqToHom_map] using!
      recoveryComparison_id.{u,v,r,w} J S X.as.unop A
  naturality_comp f g := by
    ext A
    let k := f.as.unop
    let l := g.as.unop
    have h := recoveryComparison_comp.{u,v,r,w} J S k l A
    have he := congrArg (fun z =>
      (alreadyStackEquivalence J S _).inverse.map (eqToHom (Presentation.pullObj_comp A k l).symm) ≫
        z ≫ (S.mapComp f g).hom.toNatTrans.app ((alreadyStackEquivalence J S _).inverse.obj A)) h
    cases f
    cases g
    simpa [presentationPseudofunctor, presentationFunctor, Functor.toPseudofunctor',
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      eqToHom_map, Cat.associator_hom_app, Cat.associator_inv_app, Cat.eqToHom_app,
      Category.assoc, ← Functor.map_comp, k, l, Quiver.Hom.toLoc] using! he.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Recovery restricts along the actual completion unit to the identity. -/
def recoveryUnitIso : unit.{u,v,r,w} J S ≫ recovery.{u,v,r,w} J S ≅ 𝟙 S :=
  Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (alreadyStackEquivalence J S X.as.unop).unitIso.symm) (by
      intro X Y f
      cases f
      rename_i f
      ext a
      have h := inverseSquareAcross_canonical
        (alreadyStackEquivalence J S X.as.unop) (alreadyStackEquivalence J S Y.as.unop)
        (Presentation.restriction f.unop) (S.map f.toLoc).toFunctor
        (unitComparison S J f.unop) a
      have he := congrArg (fun z => (alreadyStackEquivalence J S Y.as.unop).inverse.map
        (unitComparisonObj S J f.unop a).inv ≫ z) h
      dsimp
      simpa [recovery, recoveryComparison, unit, unitComparison, Cat.Hom.isoMk,
        Quiver.Hom.toLoc, Category.assoc, ← Functor.map_comp] using! he)

end Recovery

section Extension
variable {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}}
variable [P.IsPrestack J] [Q.IsStack J] (α : P ⟶ Q)

/-- Extend a strong transformation by applying it to descent and recovering in the target stack. -/
def extension : presentationPseudofunctor P J ⟶ Q :=
  mapCompletion J α ≫ recovery.{u,v,r,w} J Q

/-- Extension restricts to the given strong transformation along the actual unit. -/
def extensionRecovery : unit.{u,v,r,w} J P ≫ extension.{u,v,r,w} J α ≅ α :=
  (α_ (unit.{u,v,r,w} J P) (mapCompletion J α) (recovery.{u,v,r,w} J Q)).symm ≪≫
    whiskerRightIso (mapUnit.{u,v,r,w} J α) (recovery.{u,v,r,w} J Q) ≪≫
    (α_ α (unit.{u,v,r,w} J Q) (recovery.{u,v,r,w} J Q)) ≪≫
    whiskerLeftIso α (recoveryUnitIso.{u,v,r,w} J Q) ≪≫ (ρ_ α)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Modifications are determined on the actual unit because every presentation is locally in its image. -/
theorem precomp_faithful {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ Δ : β ⟶ γ)
    (h : (Bicategory.precomp Q (unit.{u,v,r,w} J P)).map Γ =
      (Bicategory.precomp Q (unit.{u,v,r,w} J P)).map Δ) : Γ = Δ := by
  have hu (Y : C) (a : P.obj (.mk (op Y))) :
      (Γ.as.app (.mk (op Y))).toNatTrans.app (unitObj P J a) =
        (Δ.as.app (.mk (op Y))).toNatTrans.app (unitObj P J a) := by
    exact congrArg (fun z => (z.as.app (.mk (op Y))).toNatTrans.app a) h
  ext X A
  apply (Q.fullyFaithfulToDescentData (J := J)
    (fun i : A.sieve.arrows.category => i.obj.hom)
    (by simpa only [Sieve.ofArrows_category] using A.covering)).map_injective
  ext i
  have hl : (Γ.as.app (.mk (op i.obj.left))).toNatTrans.app
      ((Presentation.restriction i.obj.hom).obj A) =
    (Δ.as.app (.mk (op i.obj.left))).toNatTrans.app
      ((Presentation.restriction i.obj.hom).obj A) := by
    apply (cancel_epi ((β.app (.mk (op i.obj.left))).toFunctor.map
      (localUnitIso P J A i).hom)).mp
    erw [(Γ.as.app (.mk (op i.obj.left))).toNatTrans.naturality
      (localUnitIso P J A i).hom,
      (Δ.as.app (.mk (op i.obj.left))).toNatTrans.naturality
        (localUnitIso P J A i).hom, hu]
  have hΓ := StackDescentTransformation.modification_naturality Γ.as i.obj.hom A
  have hΔ := StackDescentTransformation.modification_naturality Δ.as i.obj.hom A
  change (Γ.as.app (.mk (op i.obj.left))).toNatTrans.app
    ((Presentation.restriction i.obj.hom).obj A) ≫ _ = _ at hΓ
  rw [hl] at hΓ
  exact (cancel_epi ((StackDescentTransformation.comparison β i.obj.hom).hom.app A)).mp
    (hΓ.symm.trans hΔ)

/-- The image of a presentation is recovered from all its local unit objects. -/
def imagePresentationIso (β : presentationPseudofunctor P J ⟶ Q)
    {X : C} (A : Presentation P J X) :
    (StackDescentTransformation.map (unit.{u,v,r,w} J P ≫ β)
      (fun i : A.sieve.arrows.category => i.obj.hom)).obj A.datum ≅
    (Q.toDescentData (fun i : A.sieve.arrows.category => i.obj.hom)).obj
      ((β.app (.mk (op X))).toFunctor.obj A) :=
  StackDescentTransformation.mapCompObjIso (unit.{u,v,r,w} J P) _ β A.datum ≪≫
    (StackDescentTransformation.map β _).mapIso (presentationDescentIso.{u,v,r,w} J P A) ≪≫
    StackDescentTransformation.canonicalObjIso β _ A

/-- The local comparison used to recover images of presentations. -/
def imageLocalIso (β : presentationPseudofunctor P J ⟶ Q)
    {X : C} (A : Presentation P J X) (i : A.sieve.arrows.category) :
    (β.app (.mk (op i.obj.left))).toFunctor.obj (unitObj P J (A.datum.obj i)) ≅
      (Q.map i.obj.hom.op.toLoc).toFunctor.obj ((β.app (.mk (op X))).toFunctor.obj A) :=
  (β.app (.mk (op i.obj.left))).toFunctor.mapIso (localUnitIso P J A i) ≪≫
    (StackDescentTransformation.comparison β i.obj.hom).app A

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [Q.IsStack J] in
/-- The native descent comparison has exactly the local presentation components. -/
theorem imagePresentationIso_hom (β : presentationPseudofunctor P J ⟶ Q)
    {X : C} (A : Presentation P J X) (i : A.sieve.arrows.category) :
    (imagePresentationIso.{u,v,r,w} J β A).hom.hom i = (imageLocalIso.{u,v,r,w} J β A i).hom := by
  change 𝟙 _ ≫ _ ≫ _ = _
  simp only [Category.id_comp]
  rfl

/-- Glue every component of a modification, without an invertibility assumption. -/
def liftModificationApp {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X : C} (A : Presentation P J X) :
    (β.app (.mk (op X))).toFunctor.obj A ⟶ (γ.app (.mk (op X))).toFunctor.obj A :=
  (Q.fullyFaithfulToDescentData (J := J)
    (fun i : A.sieve.arrows.category => i.obj.hom)
    (by simpa only [Sieve.ofArrows_category] using A.covering)).preimage
      ((imagePresentationIso.{u,v,r,w} J β A).inv ≫
        StackDescentTransformation.modificationMap _ Γ.as A.datum ≫
        (imagePresentationIso.{u,v,r,w} J γ A).hom)

/-- The glued component recovers the entire native descent morphism. -/
theorem liftModificationApp_map {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X : C} (A : Presentation P J X) :
    (Q.toDescentData (fun i : A.sieve.arrows.category => i.obj.hom)).map
      (liftModificationApp.{u,v,r,w} J Γ A) =
    (imagePresentationIso.{u,v,r,w} J β A).inv ≫
      StackDescentTransformation.modificationMap _ Γ.as A.datum ≫
      (imagePresentationIso.{u,v,r,w} J γ A).hom :=
  (Q.fullyFaithfulToDescentData (J := J)
    (fun i : A.sieve.arrows.category => i.obj.hom)
    (by simpa only [Sieve.ofArrows_category] using A.covering)).map_preimage _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each glued component agrees with the prescribed modification in every local chart. -/
theorem liftModificationApp_local {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X : C} (A : Presentation P J X) (i : A.sieve.arrows.category) :
    (imageLocalIso.{u,v,r,w} J β A i).hom ≫
      (Q.map i.obj.hom.op.toLoc).toFunctor.map (liftModificationApp.{u,v,r,w} J Γ A) =
    (Γ.as.app (.mk (op i.obj.left))).toNatTrans.app (A.datum.obj i) ≫
      (imageLocalIso.{u,v,r,w} J γ A i).hom := by
  have h := congrArg (fun z => (imagePresentationIso.{u,v,r,w} J β A).hom ≫ z)
    (liftModificationApp_map.{u,v,r,w} J Γ A)
  simp only [Iso.hom_inv_id_assoc] at h
  have hi := congrArg (fun z => z.hom i) h
  simpa only [Pseudofunctor.DescentData.comp_hom, imagePresentationIso_hom.{u,v,r,w}] using! hi

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [Q.IsStack J] in
/-- Local image comparisons transport every arrow between presentations. -/
theorem imageLocalIso_arrow (β : presentationPseudofunctor P J ⟶ Q)
    {X : C} {A B : Presentation P J X} (f : A ⟶ B)
    (i : (A.sieve ⊓ B.sieve).arrows.category)
    (a : A.datum.obj (Data.index inf_le_left i) ⟶ B.datum.obj (Data.index inf_le_right i))
    (ha : unitMap P J a =
      (localUnitIso P J A (Data.index inf_le_left i)).hom ≫
        (Presentation.restriction i.obj.hom).map f ≫
        (localUnitIso P J B (Data.index inf_le_right i)).inv) :
    (β.app (.mk (op i.obj.left))).toFunctor.map (unitMap P J a) ≫
      (imageLocalIso.{u,v,r,w} J β B (Data.index inf_le_right i)).hom =
    (imageLocalIso.{u,v,r,w} J β A (Data.index inf_le_left i)).hom ≫
      (Q.map i.obj.hom.op.toLoc).toFunctor.map ((β.app (.mk (op X))).toFunctor.map f) := by
  rw [ha]
  dsimp only [imageLocalIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simpa only [Functor.map_comp, Category.assoc] using! congrArg (fun z =>
    (β.app (.mk (op i.obj.left))).toFunctor.map
      (localUnitIso P J A (Data.index inf_le_left i)).hom ≫ z)
    ((StackDescentTransformation.comparison β i.obj.hom).hom.naturality f)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Glued modification components are natural in every arrow of completed fibers. -/
theorem liftModificationApp_naturality {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X : C} {A B : Presentation P J X} (f : A ⟶ B) :
    (β.app (.mk (op X))).toFunctor.map f ≫ liftModificationApp.{u,v,r,w} J Γ B =
      liftModificationApp.{u,v,r,w} J Γ A ≫ (γ.app (.mk (op X))).toFunctor.map f := by
  apply (Q.fullyFaithfulToDescentData (J := J)
    (fun i : (A.sieve ⊓ B.sieve).arrows.category => i.obj.hom)
    (by simpa only [Sieve.ofArrows_category] using
      J.intersection_covering A.covering B.covering)).map_injective
  ext i
  let iA := Data.index (inf_le_left : A.sieve ⊓ B.sieve ≤ A.sieve) i
  let iB := Data.index (inf_le_right : A.sieve ⊓ B.sieve ≤ B.sieve) i
  let t := (localUnitIso P J A iA).hom ≫
    (Presentation.restriction i.obj.hom).map f ≫ (localUnitIso P J B iB).inv
  let a := (unitFullyFaithful P J).preimage t
  have ha : unitMap P J a = t := (unitFullyFaithful P J).map_preimage t
  have hb := imageLocalIso_arrow.{u,v,r,w} J β f i a ha
  have hc := imageLocalIso_arrow.{u,v,r,w} J γ f i a ha
  have hA := liftModificationApp_local.{u,v,r,w} J Γ A iA
  have hB := liftModificationApp_local.{u,v,r,w} J Γ B iB
  apply (cancel_epi (imageLocalIso.{u,v,r,w} J β A iA).hom).mp
  change _ ≫ (Q.map i.obj.hom.op.toLoc).toFunctor.map (_ ≫ _) =
    _ ≫ (Q.map i.obj.hom.op.toLoc).toFunctor.map (_ ≫ _)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← hb]
  rw [Category.assoc, hB, ← Category.assoc]
  have hn := (Γ.as.app (.mk (op i.obj.left))).toNatTrans.naturality a
  change (β.app (.mk (op i.obj.left))).toFunctor.map (unitMap P J a) ≫ _ =
    _ ≫ (γ.app (.mk (op i.obj.left))).toFunctor.map (unitMap P J a) at hn
  rw [hn, Category.assoc, hc, ← Category.assoc, ← hA]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [Q.IsStack J] in
/-- Images of local presentations retain both compositors under base substitution. -/
theorem imageLocalIso_pullObj (β : presentationPseudofunctor P J ⟶ Q)
    {X Y : C} (A : Presentation P J X) (k : Y ⟶ X)
    (j : (A.sieve.pullback k).arrows.category) :
    (imageLocalIso.{u,v,r,w} J β (Presentation.pullObj A k) j).hom ≫
      (Q.map j.obj.hom.op.toLoc).toFunctor.map
        ((StackDescentTransformation.comparison β k).hom.app A) =
    (imageLocalIso.{u,v,r,w} J β A (Data.pullIndex k j)).hom ≫
      (Q.mapComp k.op.toLoc j.obj.hom.op.toLoc).hom.toNatTrans.app
        ((β.app (.mk (op X))).toFunctor.obj A) := by
  have h := localUnitIso_pullObj J A k j
  have he := congrArg (fun z => z ≫ eqToHom (Presentation.pullObj_comp A k j.obj.hom).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at he
  dsimp only [imageLocalIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [he, Functor.map_comp]
  simp only [Category.assoc]
  have hc := β.naturality_comp_hom_app k.op.toLoc j.obj.hom.op.toLoc A
  have hc' := congrArg (fun z =>
    (β.app (.mk (op j.obj.left))).toFunctor.map
      (localUnitIso P J A (Data.pullIndex k j)).hom ≫ z) hc
  have hc'' := congrArg (fun z => z ≫
    (Q.mapComp k.op.toLoc j.obj.hom.op.toLoc).hom.toNatTrans.app
      ((β.app (.mk (op X))).toFunctor.obj A)) hc'
  simpa [StackDescentTransformation.comparison, presentationPseudofunctor,
    presentationFunctor, Functor.toPseudofunctor', Category.assoc] using! hc''.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Glued components satisfy the full modification substitution equation. -/
theorem liftModificationApp_substitution {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X Y : C} (A : Presentation P J X) (k : Y ⟶ X) :
    liftModificationApp.{u,v,r,w} J Γ (Presentation.pullObj A k) ≫
      (StackDescentTransformation.comparison γ k).hom.app A =
    (StackDescentTransformation.comparison β k).hom.app A ≫
      (Q.map k.op.toLoc).toFunctor.map (liftModificationApp.{u,v,r,w} J Γ A) := by
  apply (Q.fullyFaithfulToDescentData (J := J)
    (fun j : (A.sieve.pullback k).arrows.category => j.obj.hom)
    (by simpa only [Sieve.ofArrows_category] using J.pullback_stable k A.covering)).map_injective
  ext j
  apply (cancel_epi (imageLocalIso.{u,v,r,w} J β (Presentation.pullObj A k) j).hom).mp
  change _ ≫ (Q.map j.obj.hom.op.toLoc).toFunctor.map (_ ≫ _) =
    _ ≫ (Q.map j.obj.hom.op.toLoc).toFunctor.map (_ ≫ _)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc,
    liftModificationApp_local.{u,v,r,w} J Γ (Presentation.pullObj A k) j,
    Category.assoc, imageLocalIso_pullObj.{u,v,r,w} J γ A k j,
    ← Category.assoc, ← Category.assoc, imageLocalIso_pullObj.{u,v,r,w} J β A k j]
  have hn := (Q.mapComp k.op.toLoc j.obj.hom.op.toLoc).hom.toNatTrans.naturality
    (liftModificationApp.{u,v,r,w} J Γ A)
  dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hn
  simp only [Category.assoc]
  erw [← hn]
  rw [← Category.assoc, ← Category.assoc]
  erw [liftModificationApp_local.{u,v,r,w} J Γ A (Data.pullIndex k j)]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [Q.IsStack J] in
/-- At the identity chart, the local image comparison is an actual fiber isomorphism. -/
theorem imageLocalIso_identity (β : presentationPseudofunctor P J ⟶ Q)
    {X : C} (A : Presentation P J X) (hi : A.sieve (𝟙 X)) :
    (imageLocalIso.{u,v,r,w} J β A ⟨Over.mk (𝟙 X), hi⟩).hom ≫
      (Q.mapId (.mk (op X))).hom.toNatTrans.app ((β.app (.mk (op X))).toFunctor.obj A) =
    (β.app (.mk (op X))).toFunctor.map
      ((localUnitIso P J A ⟨Over.mk (𝟙 X), hi⟩).hom ≫
        eqToHom (Presentation.pullObj_id A)) := by
  dsimp only [imageLocalIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  have h := congrArg (fun z => z.toNatTrans.app A)
    (β.naturality_id_hom (.mk (op X)))
  simpa [StackDescentTransformation.comparison, presentationPseudofunctor,
    presentationFunctor, Functor.toPseudofunctor', Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, eqToHom_map] using!
    congrArg (fun z => z ≫ (Q.mapId (.mk (op X))).hom.toNatTrans.app
      ((β.app (.mk (op X))).toFunctor.obj A)) h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The glued modification recovers exactly the prescribed component on the actual unit. -/
theorem liftModificationApp_unit {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ)
    {X : C} (a : P.obj (.mk (op X))) :
    liftModificationApp.{u,v,r,w} J Γ (unitObj P J a) =
      (Γ.as.app (.mk (op X))).toNatTrans.app a := by
  let A := unitObj P J a
  let i : A.sieve.arrows.category := ⟨Over.mk (𝟙 X), by trivial⟩
  let e := localUnitIso P J A i ≪≫ eqToIso (Presentation.pullObj_id A)
  let b := (unitFullyFaithful P J).preimage e.hom
  have hb : unitMap P J b = e.hom := (unitFullyFaithful P J).map_preimage e.hom
  have h := liftModificationApp_local.{u,v,r,w} J Γ A i
  have he := congrArg (fun z => z ≫ (Q.mapId (.mk (op X))).hom.toNatTrans.app
    ((γ.app (.mk (op X))).toFunctor.obj A)) h
  have hn := (Q.mapId (.mk (op X))).hom.toNatTrans.naturality
    (liftModificationApp.{u,v,r,w} J Γ A)
  simp only [Category.assoc] at he
  erw [hn] at he
  rw [← Category.assoc] at he
  erw [imageLocalIso_identity.{u,v,r,w} J β A i.property,
    imageLocalIso_identity.{u,v,r,w} J γ A i.property] at he
  have hg := (Γ.as.app (.mk (op X))).toNatTrans.naturality b
  change (β.app (.mk (op X))).toFunctor.map (unitMap P J b) ≫ _ =
    _ ≫ (γ.app (.mk (op X))).toFunctor.map (unitMap P J b) at hg
  rw [hb] at hg
  apply (cancel_epi ((β.app (.mk (op X))).toFunctor.map e.hom)).mp
  exact he.trans hg.symm

/-- The glued full modification, including its substitution coherence. -/
def liftModification {β γ : presentationPseudofunctor P J ⟶ Q}
    (Γ : unit.{u,v,r,w} J P ≫ β ⟶ unit.{u,v,r,w} J P ≫ γ) : β ⟶ γ :=
  ⟨{ app X := NatTrans.toCatHom₂
       { app A := liftModificationApp.{u,v,r,w} J Γ A
         naturality {A B} f := liftModificationApp_naturality.{u,v,r,w} J Γ f }
     naturality {X Y} k := by
       ext A
       exact liftModificationApp_substitution.{u,v,r,w} J Γ A k.as.unop }⟩

instance unitPrecomp_faithful :
    (Bicategory.precomp Q (unit.{u,v,r,w} J P)).Faithful where
  map_injective h := precomp_faithful.{u,v,r,w} J _ _ h

instance unitPrecomp_full : (Bicategory.precomp Q (unit.{u,v,r,w} J P)).Full where
  map_surjective Γ := ⟨liftModification.{u,v,r,w} J Γ, by
    ext X a
    simpa only [liftModification] using! liftModificationApp_unit.{u,v,r,w} J Γ a⟩

instance unitPrecomp_essSurj : (Bicategory.precomp Q (unit.{u,v,r,w} J P)).EssSurj where
  mem_essImage α := ⟨extension.{u,v,r,w} J α, ⟨extensionRecovery.{u,v,r,w} J α⟩⟩

instance unitPrecomp_isEquivalence :
    (Bicategory.precomp Q (unit.{u,v,r,w} J P)).IsEquivalence where

/-- Precomposition with the actual unit gives the full category equivalence into every stack. -/
def universalEquivalence : (presentationPseudofunctor P J ⟶ Q) ≌ (P ⟶ Q) :=
  (Bicategory.precomp Q (unit.{u,v,r,w} J P)).asEquivalence

@[simp] theorem universalEquivalence_functor :
    (universalEquivalence.{u,v,r,w} J (P := P) (Q := Q)).functor =
      Bicategory.precomp Q (unit.{u,v,r,w} J P) := rfl

variable {Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}} [Q'.IsStack J]

/-- The full reflection is natural under postcomposition by a strong transformation of stacks. -/
def postcompositionSquare (k : Q ⟶ Q') :
    (universalEquivalence.{u,v,r,w} J (P := P) (Q := Q)).functor ⋙
        Bicategory.postcomp P k ≅
      Bicategory.postcomp (presentationPseudofunctor P J) k ⋙
        (universalEquivalence.{u,v,r,w} J (P := P) (Q := Q')).functor :=
  Bicategory.associatorNatIsoMiddle (unit.{u,v,r,w} J P) k

/-- Full faithfulness is retained by the extension into a stack. -/
def extensionFullyFaithful
    (hα : ∀ X : C, (StackDescentTransformation.component α X).FullyFaithful) (X : C) :
    ((extension.{u,v,r,w} J α).app (.mk (op X))).toFunctor.FullyFaithful :=
  (mapPresentationFullyFaithful J α hα).comp
    (Functor.FullyFaithful.ofFullyFaithful (alreadyStackEquivalence J Q X).inverse)

/-- A covering local presentation in the target lifts to an actual completion object. -/
def localComparisonObj
    (hα : ∀ X : C, (StackDescentTransformation.component α X).FullyFaithful)
    {X : C} (R : Sieve X) (hR : R ∈ J X) (b : Q.obj (.mk (op X)))
    (a : ∀ i : R.arrows.category, P.obj (.mk (op i.obj.left)))
    (e : ∀ i, (StackDescentTransformation.component α i.obj.left).obj (a i) ≅
      (Q.map i.obj.hom.op.toLoc).toFunctor.obj b) : Presentation P J X :=
  ⟨R, hR, StackDescentTransformation.liftData α hα
    ((Q.toDescentData (fun i : R.arrows.category => i.obj.hom)).obj b) a e⟩

/-- The comparison recovers the full target descent datum. -/
def localComparisonIso
    (hα : ∀ X : C, (StackDescentTransformation.component α X).FullyFaithful)
    {X : C} (R : Sieve X) (hR : R ∈ J X) (b : Q.obj (.mk (op X)))
    (a : ∀ i : R.arrows.category, P.obj (.mk (op i.obj.left)))
    (e : ∀ i, (StackDescentTransformation.component α i.obj.left).obj (a i) ≅
      (Q.map i.obj.hom.op.toLoc).toFunctor.obj b) :
    mapPresentationObj J α (localComparisonObj.{u,v,r,w} J α hα R hR b a e) ≅ unitObj Q J b :=
  Presentation.isoOfData _ _ hR le_rfl le_top
    (StackDescentTransformation.liftDataIso α hα
      ((Q.toDescentData (fun i : R.arrows.category => i.obj.hom)).obj b) a e)

/-- Local generation of a target stack gives essential surjectivity of the actual extension. -/
def extensionCoversObject
    (hα : ∀ X : C, (StackDescentTransformation.component α X).FullyFaithful)
    {X : C} (R : Sieve X) (hR : R ∈ J X) (b : Q.obj (.mk (op X)))
    (a : ∀ i : R.arrows.category, P.obj (.mk (op i.obj.left)))
    (e : ∀ i, (StackDescentTransformation.component α i.obj.left).obj (a i) ≅
      (Q.map i.obj.hom.op.toLoc).toFunctor.obj b) :
    ((extension.{u,v,r,w} J α).app (.mk (op X))).toFunctor.obj
      (localComparisonObj.{u,v,r,w} J α hα R hR b a e) ≅ b :=
  (alreadyStackEquivalence J Q X).inverse.mapIso
    (localComparisonIso.{u,v,r,w} J α hα R hR b a e) ≪≫
      (alreadyStackEquivalence J Q X).unitIso.symm.app b

/-- A fully faithful, covering-locally generating presentation compares to its completion. -/
def comparisonEquivalence
    (hα : ∀ X : C, (StackDescentTransformation.component α X).FullyFaithful)
    (hlocal : ∀ (X : C) (b : Q.obj (.mk (op X))),
      ∃ R : Sieve X, R ∈ J X ∧ ∀ i : R.arrows.category,
        ∃ a : P.obj (.mk (op i.obj.left)), Nonempty
          ((StackDescentTransformation.component α i.obj.left).obj a ≅
            (Q.map i.obj.hom.op.toLoc).toFunctor.obj b)) (X : C) :
    Presentation P J X ≌ Q.obj (.mk (op X)) := by
  let L := ((extension.{u,v,r,w} J α).app (.mk (op X))).toFunctor
  letI : L.Full := (extensionFullyFaithful.{u,v,r,w} J α hα X).full
  letI : L.Faithful := (extensionFullyFaithful.{u,v,r,w} J α hα X).faithful
  letI : L.EssSurj := ⟨fun b => by
    obtain ⟨R, hR, h⟩ := hlocal X b
    choose a ha using h
    let e := fun i => Classical.choice (ha i)
    exact ⟨localComparisonObj.{u,v,r,w} J α hα R hR b a e,
      ⟨extensionCoversObject.{u,v,r,w} J α hα R hR b a e⟩⟩⟩
  letI : L.IsEquivalence := {}
  exact L.asEquivalence

end Extension

section AlreadyStack
variable (S : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [S.IsStack J]

/-- The other recovery composite is an actual invertible modification. -/
def recoveryCounit : recovery.{u,v,r,w} J S ≫ unit.{u,v,r,w} J S ≅
    𝟙 (presentationPseudofunctor S J) := by
  letI := presentationIsStack.{u,v,r,w} J S
  letI := unitPrecomp_full.{u,v,r,w} J (P := S) (Q := presentationPseudofunctor S J)
  letI := unitPrecomp_faithful.{u,v,r,w} J (P := S) (Q := presentationPseudofunctor S J)
  exact (Bicategory.precomp (presentationPseudofunctor S J) (unit.{u,v,r,w} J S)).preimageIso
    ((α_ (unit.{u,v,r,w} J S) (recovery.{u,v,r,w} J S) (unit.{u,v,r,w} J S)).symm ≪≫
      whiskerRightIso (recoveryUnitIso.{u,v,r,w} J S) (unit.{u,v,r,w} J S) ≪≫
      (λ_ (unit.{u,v,r,w} J S)) ≪≫ (ρ_ (unit.{u,v,r,w} J S)).symm)

end AlreadyStack

end SquareKit.OriginalSiteStackification

import SquareKit.HomwisePrestackification.Sheafification
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Groupoid

/-!
# Corrected homs and fiber categories

The object set is retained. The homs are sections of the sheafification of
the native slice hom presheaf. Enrichment supplies the category laws;
the operation and unit equations below expose their native meaning.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory MonoidalCategory
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v r w

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})
variable {X : C} (M N P : F.obj (.mk (op X)))

/-- The sheafification of the native hom presheaf on the original slice site. -/
def homSheaf : Sheaf (J.over X) (Type r) :=
  (presheafToSheaf (J.over X) (Type r)).obj (F.presheafHom M N)

namespace Internal

attribute [local instance] sheafificationMonoidal

def rawId : 𝟙_ ((Over X)ᵒᵖ ⥤ Type r) ⟶ F.presheafHom M M where
  app _ := ↾fun _ => 𝟙 _
  naturality A B p := by
    ext x
    dsimp [Pseudofunctor.presheafHom, pullHom]
    simp [← Cat.Hom₂.comp_app]

def rawComp : F.presheafHom M N ⊗ F.presheafHom N P ⟶ F.presheafHom M P where
  app _ := ↾fun fg => fg.1 ≫ fg.2
  naturality A B p := by
    ext ⟨f, g⟩
    change pullHom f p.unop.left B.unop.hom B.unop.hom ≫
      pullHom g p.unop.left B.unop.hom B.unop.hom =
        pullHom (f ≫ g) p.unop.left B.unop.hom B.unop.hom
    dsimp [pullHom]
    simp [Functor.map_comp, Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app]

@[instance_reducible]
def rawEnrichment : EnrichedCategory ((Over X)ᵒᵖ ⥤ Type r)
    (F.obj (.mk (op X))) where
  Hom := F.presheafHom
  id := rawId F
  comp := rawComp F
  id_comp M N := by ext A f; exact Category.id_comp f
  comp_id M N := by ext A f; exact Category.comp_id f
  assoc M N P Q := by ext A ⟨f, g, h⟩; exact Category.assoc f g h

@[instance_reducible]
def sheafEnrichment : EnrichedCategory ((Over X)ᵒᵖ ⥤ Type r)
    (F.obj (.mk (op X))) := by
  letI := rawEnrichment (F := F) (X := X)
  exact CategoryTheory.instEnrichedCategoryTransportEnrichment
    (F := sheafification (J.over X) (Type r))

def sheafId : 𝟙_ ((Over X)ᵒᵖ ⥤ Type r) ⟶ (homSheaf J F M M).obj :=
  Functor.LaxMonoidal.ε (sheafification (J.over X) (Type r)) ≫
    sheafifyMap (J.over X) (rawId F M)

def sheafComp :
    (homSheaf J F M N).obj ⊗ (homSheaf J F N P).obj ⟶ (homSheaf J F M P).obj :=
  Functor.LaxMonoidal.μ (sheafification (J.over X) (Type r)) _ _ ≫
    sheafifyMap (J.over X) (rawComp F M N P)

theorem sheafId_unit :
    sheafId J F M = rawId F M ≫ toSheafify (J.over X) (F.presheafHom M M) := by
  rw [sheafId, ← toSheafify_tensorUnit, ← toSheafify_naturality]

theorem sheafComp_unit :
    (toSheafify (J.over X) (F.presheafHom M N) ⊗ₘ
      toSheafify (J.over X) (F.presheafHom N P)) ≫ sheafComp J F M N P =
      rawComp F M N P ≫ toSheafify (J.over X) (F.presheafHom M P) := by
  rw [sheafComp, ← Category.assoc, ← toSheafify_tensor, ← toSheafify_naturality]

/-- Objects of a fiber, with arrows evaluated at a slice object. -/
structure Section (_J : GrothendieckTopology C)
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}) {X : C} (_A : Over X) : Type w where
  obj : F.obj (.mk (op X))

instance (A : Over X) : Category.{r} (Section J F A) where
  Hom M N := (homSheaf J F M.obj N.obj).obj.obj (op A)
  id M := (sheafId J F M.obj).app (op A) PUnit.unit
  comp f g := (sheafComp J F _ _ _).app (op A) (f, g)
  id_comp {M N} f := by
    rcases M with ⟨M⟩
    rcases N with ⟨N⟩
    have he : (λ_ (homSheaf J F M N).obj).inv ≫
        sheafId J F M ▷ (homSheaf J F M N).obj ≫ sheafComp J F M M N = 𝟙 _ :=
      (sheafEnrichment J F (X := X)).id_comp M N
    have h := congr($(he).app (op A) f)
    simpa using! h
  comp_id {M N} f := by
    rcases M with ⟨M⟩
    rcases N with ⟨N⟩
    have he : (ρ_ (homSheaf J F M N).obj).inv ≫
        (homSheaf J F M N).obj ◁ sheafId J F N ≫ sheafComp J F M N N = 𝟙 _ :=
      (sheafEnrichment J F (X := X)).comp_id M N
    have h := congr($(he).app (op A) f)
    simpa using! h
  assoc {M N P Q} f g h := by
    rcases M with ⟨M⟩
    rcases N with ⟨N⟩
    rcases P with ⟨P⟩
    rcases Q with ⟨Q⟩
    have he : (α_ (homSheaf J F M N).obj (homSheaf J F N P).obj
        (homSheaf J F P Q).obj).inv ≫
        sheafComp J F M N P ▷ (homSheaf J F P Q).obj ≫ sheafComp J F M P Q =
      (homSheaf J F M N).obj ◁ sheafComp J F N P Q ≫ sheafComp J F M N Q :=
      (sheafEnrichment J F (X := X)).assoc M N P Q
    have hh := congr($(he).app (op A) (f, (g, h)))
    simpa using! hh

def sectionObj (A : Over X) (M : F.obj (.mk (op X))) : Section J F A := ⟨M⟩

def sectionUnit (A : Over X) {M N : F.obj (.mk (op X))}
    (f : (F.presheafHom M N).obj (op A)) :
    sectionObj J F A M ⟶ sectionObj J F A N :=
  (toSheafify (J.over X) (F.presheafHom M N)).app (op A) f

@[simp]
theorem sectionUnit_id (A : Over X) (M : F.obj (.mk (op X))) :
    sectionUnit J F A (M := M) (𝟙 _) = 𝟙 (sectionObj J F A M) := by
  exact (congr($(sheafId_unit J F M).app (op A) PUnit.unit)).symm

@[simp]
theorem sectionUnit_comp (A : Over X) {M N P : F.obj (.mk (op X))}
    (f : (F.presheafHom M N).obj (op A)) (g : (F.presheafHom N P).obj (op A)) :
    sectionUnit J F A (f ≫ g) = sectionUnit J F A f ≫ sectionUnit J F A g := by
  exact (congr($(sheafComp_unit J F M N P).app (op A) (f, g))).symm

/-- Restriction of sections is a functor before assembling the indexed category. -/
def sectionMap {A B : Over X} (a : A ⟶ B) : Section J F B ⥤ Section J F A where
  obj M := ⟨M.obj⟩
  map {M N} f := (homSheaf J F M.obj N.obj).obj.map a.op f
  map_id M := by
    exact (congr($((sheafId J F M.obj).naturality a.op) PUnit.unit)).symm
  map_comp {M N P} f g := by
    exact (congr($((sheafComp J F M.obj N.obj P.obj).naturality a.op) (f, g))).symm

@[simp]
theorem sectionMap_unit {A B : Over X} (a : A ⟶ B)
    {M N : F.obj (.mk (op X))} (f : (F.presheafHom M N).obj (op B)) :
    (sectionMap J F a).map (sectionUnit J F B f) =
      sectionUnit J F A ((F.presheafHom M N).map a.op f) :=
  (congr($((toSheafify (J.over X) (F.presheafHom M N)).naturality a.op) f)).symm

def rawSection {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    𝟙_ ((Over X)ᵒᵖ ⥤ Type r) ⟶ F.presheafHom M N where
  app A := ↾fun _ => (F.map A.unop.hom.op.toLoc).toFunctor.map f
  naturality A B a := by
    ext x
    exact (F.mapComp'_naturality_2 A.unop.hom.op.toLoc a.unop.left.op.toLoc
      B.unop.hom.op.toLoc (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w]) f).symm

def sheafSection {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    𝟙_ ((Over X)ᵒᵖ ⥤ Type r) ⟶ (homSheaf J F M N).obj :=
  rawSection F f ≫ toSheafify (J.over X) (F.presheafHom M N)

def rawHomMap {M' M N N' : F.obj (.mk (op X))} (f : M' ⟶ M) (g : N ⟶ N') :
    F.presheafHom M N ⟶ F.presheafHom M' N' :=
  (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.toUnit _ ≫ rawSection F f) (𝟙 _) ≫ rawComp F M' M N) ≫
    (CartesianMonoidalCategory.lift
      (𝟙 _) (CartesianMonoidalCategory.toUnit _ ≫ rawSection F g) ≫ rawComp F M' N N')

@[simp]
theorem rawHomMap_app {M' M N N' : F.obj (.mk (op X))} (f : M' ⟶ M) (g : N ⟶ N')
    (A : Over X) (h : (F.presheafHom M N).obj (op A)) :
    (rawHomMap F f g).app (op A) h =
      (F.map A.hom.op.toLoc).toFunctor.map f ≫ h ≫
        (F.map A.hom.op.toLoc).toFunctor.map g :=
  Category.assoc _ _ _

def sectionFunctor (A : Over X) : F.obj (.mk (op X)) ⥤ Section J F A where
  obj := sectionObj J F A
  map f := sectionUnit J F A ((F.map A.hom.op.toLoc).toFunctor.map f)
  map_id M := by rw [CategoryTheory.Functor.map_id, sectionUnit_id]
  map_comp f g := by rw [CategoryTheory.Functor.map_comp, sectionUnit_comp]

@[simp]
theorem sectionMap_sectionFunctor {A B : Over X} (a : A ⟶ B)
    {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (sectionMap J F a).map ((sectionFunctor J F B).map f) =
      (sectionFunctor J F A).map f :=
  (congr($((sheafSection J F f).naturality a.op) PUnit.unit)).symm

/-- Conjugation and, more generally, pre- and postcomposition by original arrows. -/
def sheafHomMap {M' M N N' : F.obj (.mk (op X))} (f : M' ⟶ M) (g : N ⟶ N') :
    (homSheaf J F M N).obj ⟶ (homSheaf J F M' N').obj where
  app A := ↾fun h => (sectionFunctor J F A.unop).map f ≫ h ≫
    (sectionFunctor J F A.unop).map g
  naturality A B a := by
    ext h
    change (sectionFunctor J F B.unop).map f ≫
        (sectionMap J F a.unop).map h ≫ (sectionFunctor J F B.unop).map g =
      (sectionMap J F a.unop).map ((sectionFunctor J F A.unop).map f ≫ h ≫
        (sectionFunctor J F A.unop).map g)
    simp only [Functor.map_comp, sectionMap_sectionFunctor]

@[simp]
theorem sheafHomMap_unit {M' M N N' : F.obj (.mk (op X))} (f : M' ⟶ M) (g : N ⟶ N')
    (A : Over X) (h : (F.presheafHom M N).obj (op A)) :
    (sheafHomMap J F f g).app (op A) (sectionUnit J F A h) =
      sectionUnit J F A ((F.map A.hom.op.toLoc).toFunctor.map f ≫ h ≫
        (F.map A.hom.op.toLoc).toFunctor.map g) := by
  exact (sectionUnit_comp J F A _ _).trans
    (congrArg (fun k => sectionUnit J F A _ ≫ k) (sectionUnit_comp J F A _ _)) |>.symm

section Groupoid

variable [∀ X : C, IsGroupoid (F.obj (.mk (op X)))]

def rawInv : F.presheafHom M N ⟶ F.presheafHom N M where
  app _ := ↾fun f => inv f
  naturality A B p := by
    ext f
    change inv (pullHom f p.unop.left B.unop.hom B.unop.hom) =
      pullHom (inv f) p.unop.left B.unop.hom B.unop.hom
    apply IsIso.inv_eq_of_hom_inv_id
    dsimp [pullHom]
    simp [Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app, ← Cat.Hom₂.comp_app]

def sheafInv : (homSheaf J F M N).obj ⟶ (homSheaf J F N M).obj :=
  sheafifyMap (J.over X) (rawInv F M N)

@[simp]
theorem sheafInv_unit (A : Over X) (f : (F.presheafHom M N).obj (op A)) :
    (sheafInv J F M N).app (op A) (sectionUnit J F A f) =
      sectionUnit J F A (inv f) :=
  (congr($(toSheafify_naturality (J.over X) (rawInv F M N)).app (op A) f)).symm

variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]

theorem sheafComp_inv :
    CartesianMonoidalCategory.lift (𝟙 (homSheaf J F M N).obj) (sheafInv J F M N) ≫
        sheafComp J F M N M =
      CartesianMonoidalCategory.toUnit _ ≫ sheafId J F M := by
  apply local_hom_ext (J.over X) (toSheafify (J.over X) (F.presheafHom M N))
    (homSheaf J F M M).property
  ext A f
  change (sectionUnit J F A.unop f) ≫
      (sheafInv J F M N).app A (sectionUnit J F A.unop f) =
    𝟙 (sectionObj J F A.unop M)
  rw [sheafInv_unit, ← sectionUnit_comp, IsIso.hom_inv_id, sectionUnit_id]

theorem sheafInv_comp :
    CartesianMonoidalCategory.lift (sheafInv J F M N) (𝟙 (homSheaf J F M N).obj) ≫
        sheafComp J F N M N =
      CartesianMonoidalCategory.toUnit _ ≫ sheafId J F N := by
  apply local_hom_ext (J.over X) (toSheafify (J.over X) (F.presheafHom M N))
    (homSheaf J F N N).property
  ext A f
  change (sheafInv J F M N).app A (sectionUnit J F A.unop f) ≫
      (sectionUnit J F A.unop f) = 𝟙 (sectionObj J F A.unop N)
  rw [sheafInv_unit, ← sectionUnit_comp, IsIso.inv_hom_id, sectionUnit_id]

instance (A : Over X) : IsGroupoid (Section J F A) where
  all_isIso {M N} f := ⟨⟨(sheafInv J F M.obj N.obj).app (op A) f,
    congr($(sheafComp_inv J F M.obj N.obj).app (op A) f),
    congr($(sheafInv_comp J F M.obj N.obj).app (op A) f)⟩⟩

end Groupoid

end Internal

open Internal

/-- The corrected fiber has exactly the input objects. -/
abbrev Fiber (X : C) := Section J F (Over.mk (𝟙 X))

def ofObj (M : F.obj (.mk (op X))) : Fiber J F X := ⟨M⟩

def toObj (M : Fiber J F X) : F.obj (.mk (op X)) := M.obj

omit [∀ X : C, HasSheafify (J.over X) (Type r)] in
@[simp] theorem toObj_ofObj (M : F.obj (.mk (op X))) :
    toObj J F (ofObj J F M) = M := rfl

omit [∀ X : C, HasSheafify (J.over X) (Type r)] in
@[simp] theorem ofObj_toObj (M : Fiber J F X) :
    ofObj J F (toObj J F M) = M := rfl

/-- The actual homwise unit, including the input's identity constraint. -/
def unitHom {M N : F.obj (.mk (op X))} (f : M ⟶ N) : ofObj J F M ⟶ ofObj J F N :=
  sectionUnit J F (Over.mk (𝟙 X)) (F.presheafHomObjHomEquiv f)

theorem homEquiv_eq_mapId {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    F.presheafHomObjHomEquiv f = (F.map (𝟙 X).op.toLoc).toFunctor.map f :=
  NatIso.naturality_2 (Cat.Hom.toNatIso (F.mapId (.mk (op X)))) f

theorem unitHom_eq_sectionFunctor {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    unitHom J F f = (sectionFunctor J F (Over.mk (𝟙 X))).map f := by
  unfold unitHom
  rw [homEquiv_eq_mapId]
  rfl

@[simp]
theorem unitHom_id (M : F.obj (.mk (op X))) :
    unitHom J F (𝟙 M) = 𝟙 (ofObj J F M) := by
  have h : F.presheafHomObjHomEquiv (𝟙 M) = 𝟙 _ := by
    simp [Pseudofunctor.presheafHomObjHomEquiv]
  unfold unitHom
  rw [h, sectionUnit_id]
  rfl

@[simp, reassoc]
theorem unitHom_comp {M N P : F.obj (.mk (op X))} (f : M ⟶ N) (g : N ⟶ P) :
    unitHom J F (f ≫ g) = unitHom J F f ≫ unitHom J F g := by
  have h : F.presheafHomObjHomEquiv (f ≫ g) =
      F.presheafHomObjHomEquiv f ≫ F.presheafHomObjHomEquiv g :=
    Iso.homCongr_comp _ _ _ f g
  unfold unitHom
  rw [h, sectionUnit_comp]

def unitFunctor (X : C) : F.obj (.mk (op X)) ⥤ Fiber J F X where
  obj := ofObj J F
  map := unitHom J F
  map_id := unitHom_id J F
  map_comp := unitHom_comp J F

@[simp]
theorem unitFunctor_map {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    (unitFunctor J F X).map f = unitHom J F f := rfl

@[simp]
theorem unitHom_eqToHom {M N : F.obj (.mk (op X))} (h : M = N) :
    unitHom J F (eqToHom h) = eqToHom (congrArg (ofObj J F) h) := by
  cases h
  exact unitHom_id J F M

/-- Already-prestack hom recovery uses this unit, rather than a chosen bijection. -/
def recoveredHomEquiv [F.IsPrestack J] : (M ⟶ N) ≃ (ofObj J F M ⟶ ofObj J F N) :=
  F.presheafHomObjHomEquiv.trans
    (((isoSheafify (J.over X) (Pseudofunctor.IsPrestack.isSheaf J M N)).app
      (op (Over.mk (𝟙 X)))).toEquiv)

@[simp]
theorem recoveredHomEquiv_apply [F.IsPrestack J] (f : M ⟶ N) :
    recoveredHomEquiv J F M N f = (unitFunctor J F X).map f := rfl

section GroupoidUnit

variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable [∀ X : C, IsGroupoid (F.obj (.mk (op X)))]

@[simp]
theorem unitHom_inv {M N : F.obj (.mk (op X))} (f : M ⟶ N) :
    unitHom J F (inv f) = inv (unitHom J F f) :=
  (unitFunctor J F X).map_inv f

end GroupoidUnit

end SquareKit.HomwisePrestackification

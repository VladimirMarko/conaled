import Applications.Geometry.SmoothSite

/-! Native relative affine-line maps and their section observations. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace AlgebraicGeometry.Motivic.RelativeAffineLine
universe u
variable {S T X Y : Scheme.{u}}

/-- The one-dimensional native affine space over any scheme. -/
abbrev Line (S : Scheme.{u}) := AffineSpace PUnit.{u+1} S
/-- Its structure map. -/
abbrev projection (S : Scheme.{u}) : Line S ⟶ S := Line S ↘ S
/-- Its single coordinate. -/
abbrev coordinate (S : Scheme.{u}) : Γ(Line S, ⊤) := AffineSpace.coord S PUnit.unit
/-- A map to the affine line from a native global section. -/
def ofSection (f : X ⟶ S) (a : Γ(X, ⊤)) : X ⟶ Line S :=
  AffineSpace.homOfVector f (fun _ ↦ a)

@[reassoc (attr := simp)]
lemma ofSection_projection (f : X ⟶ S) (a : Γ(X, ⊤)) :
    ofSection f a ≫ projection S = f := AffineSpace.homOfVector_over _ _
@[simp]
lemma ofSection_coordinate (f : X ⟶ S) (a : Γ(X, ⊤)) :
    (ofSection f a).appTop (coordinate S) = a := AffineSpace.homOfVector_appTop_coord _ _ _

/-- One-coordinate recovery of the native affine-space functor of points. -/
def sectionEquiv (f : X ⟶ S) : {a : X ⟶ Line S // a ≫ projection S = f} ≃ Γ(X, ⊤) where
  toFun a := a.1.appTop (coordinate S)
  invFun a := ⟨ofSection f a, ofSection_projection f a⟩
  left_inv a := by
    apply Subtype.ext
    apply AffineSpace.hom_ext
    · simp [a.2]
    · intro i; cases i; simp
  right_inv a := ofSection_coordinate f a

@[reassoc]
lemma ofSection_naturality (g : Y ⟶ X) (f : X ⟶ S) (a : Γ(X, ⊤)) :
    g ≫ ofSection f a = ofSection (g ≫ f) (g.appTop a) :=
  AffineSpace.comp_homOfVector _ _ _

/-- Zero and one are actual sections of the relative affine line. -/
def zero (S : Scheme.{u}) : S ⟶ Line S := ofSection (𝟙 S) 0
def one (S : Scheme.{u}) : S ⟶ Line S := ofSection (𝟙 S) 1

@[reassoc (attr := simp)] lemma zero_projection (S : Scheme.{u}) : zero S ≫ projection S = 𝟙 S := by simp [zero]
@[reassoc (attr := simp)] lemma one_projection (S : Scheme.{u}) : one S ≫ projection S = 𝟙 S := by simp [one]

/-- The fiber product on which multiplication is defined. -/
abbrev Pair (S : Scheme.{u}) := pullback (projection S) (projection S)
/-- Multiplication is constructed from the product of the two coordinate sections. -/
def multiply (S : Scheme.{u}) : Pair S ⟶ Line S :=
  ofSection (pullback.fst (projection S) (projection S) ≫ projection S)
    ((pullback.fst (projection S) (projection S)).appTop (coordinate S) *
      (pullback.snd (projection S) (projection S)).appTop (coordinate S))

/-- Pair maps specified by arbitrary sections over a test scheme. -/
def pairSections (f : X ⟶ S) (a b : Γ(X, ⊤)) : X ⟶ Pair S :=
  pullback.lift (ofSection f a) (ofSection f b) (by simp)

@[reassoc]
lemma multiply_sections (f : X ⟶ S) (a b : Γ(X, ⊤)) :
    pairSections f a b ≫ multiply S = ofSection f (a*b) := by
  apply AffineSpace.hom_ext
  · simp [pairSections, multiply]
  · intro i; cases i
    have ha : (pairSections f a b).appTop
        ((pullback.fst (projection S) (projection S)).appTop (coordinate S)) = a := by
      simpa only [pairSections, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ofSection_coordinate] using
        congrArg (fun k ↦ k.appTop (coordinate S))
          (pullback.lift_fst (ofSection f a) (ofSection f b) (by simp))
    have hb : (pairSections f a b).appTop
        ((pullback.snd (projection S) (projection S)).appTop (coordinate S)) = b := by
      simpa only [pairSections, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ofSection_coordinate] using
        congrArg (fun k ↦ k.appTop (coordinate S))
          (pullback.lift_snd (ofSection f a) (ofSection f b) (by simp))
    simpa [multiply] using congrArg₂ (fun x y ↦ x*y) ha hb

/-- Base-change map of native affine spaces. -/
abbrev map (f : T ⟶ S) : Line T ⟶ Line S := AffineSpace.map PUnit f

@[reassoc]
lemma map_ofSection (f : T ⟶ S) (g : X ⟶ T) (a : Γ(X, ⊤)) :
    ofSection g a ≫ map f = ofSection (g ≫ f) a := by
  apply AffineSpace.hom_ext
  · simp [map]
  · intro i; cases i; simp [map]

@[simp] lemma map_id (S : Scheme.{u}) : map (𝟙 S) = 𝟙 (Line S) := AffineSpace.map_id _
@[reassoc] lemma map_comp (f : T ⟶ S) (g : X ⟶ T) :
    map (g ≫ f) = map g ≫ map f := AffineSpace.map_comp _ _

/-- The relative line square is an actual pullback. -/
lemma isPullback_map (f : T ⟶ S) : IsPullback (map f) (projection T) (projection S) f :=
  AffineSpace.isPullback_map f

/-- The relative affine line is an object of the full smooth finite-presentation site. -/
def siteObject (S : Scheme.{u}) : SmoothSite S := SmoothSite.mk (projection S)

/-- Arbitrary base change of the represented line is the native line over the new base. -/
def baseChangeIso (f : T ⟶ S) :
    (SmoothSite.baseChange f).obj (siteObject S) ≅ siteObject T :=
  MorphismProperty.Over.isoMk (isPullback_map f).isoPullback.symm
    (isPullback_map f).isoPullback_inv_snd

@[reassoc (attr := simp)] lemma baseChangeIso_map (f : T ⟶ S) :
    (baseChangeIso f).hom.left ≫ map f = pullback.fst (projection S) f := by
  simp [baseChangeIso]

/-- The inverse line comparison respects composition of arbitrary base maps. -/
lemma baseChangeIso_comp_inv (f : T ⟶ S) (g : X ⟶ T) :
    (baseChangeIso g).inv ≫
      (SmoothSite.baseChange g).map (baseChangeIso f).inv ≫
      (SmoothSite.baseChangeComp f g).inv.app (siteObject S) =
        (baseChangeIso (g ≫ f)).inv := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext <;>
    simp [baseChangeIso, SmoothSite.baseChange, SmoothSite.baseChangeComp,
      siteObject, SmoothSite.mk, Category.assoc]

/-- At the identity base map, the line comparison is the site unit. -/
lemma baseChangeIso_id (S : Scheme.{u}) :
    (baseChangeIso (𝟙 S)).hom = (SmoothSite.baseChangeId S).hom.app (siteObject S) := by
  apply MorphismProperty.Over.Hom.ext
  change (isPullback_map (𝟙 S)).isoPullback.inv = pullback.fst (projection S) (𝟙 S)
  simpa only [map_id, Category.comp_id] using (isPullback_map (𝟙 S)).isoPullback_inv_fst

/-- The line over a general site object is again a smooth finitely presented object over S. -/
def productObject (X : SmoothSite S) : SmoothSite S :=
  SmoothSite.mk (projection X.left ≫ X.hom)


/-- Forming the line over a site object acts on every morphism of the full site. -/
def productFunctor (S : Scheme.{u}) : SmoothSite S ⥤ SmoothSite S where
  obj := productObject
  map a := MorphismProperty.Over.homMk (map a.left) (by
    change map a.left ≫ projection _ ≫ _ = projection _ ≫ _
    simp only [map, AffineSpace.map_over_assoc, MorphismProperty.Over.w a])
  map_id X := by apply MorphismProperty.Over.Hom.ext; exact map_id X.left
  map_comp a b := by apply MorphismProperty.Over.Hom.ext; exact map_comp b.left a.left

/-- Pasting the native line square with the scheme pullback constructs product
recovery after arbitrary change of base. -/
lemma productBaseChangeSquare (f : T ⟶ S) (X : SmoothSite S) :
    IsPullback (map (pullback.fst X.hom f))
      (projection (pullback X.hom f) ≫ pullback.snd X.hom f)
      (projection X.left ≫ X.hom) f :=
  (isPullback_map (pullback.fst X.hom f)).paste_vert (IsPullback.of_hasPullback X.hom f)

/-- Actual comparison between the product over the pulled-back scheme and the
pullback of the original product. -/
def productBaseChangeIso (f : T ⟶ S) (X : SmoothSite S) :
    productObject ((SmoothSite.baseChange f).obj X) ≅
      (SmoothSite.baseChange f).obj (productObject X) :=
  MorphismProperty.Over.isoMk (productBaseChangeSquare f X).isoPullback
    (productBaseChangeSquare f X).isoPullback_hom_snd

@[reassoc (attr := simp)] lemma productBaseChangeIso_fst (f : T ⟶ S) (X : SmoothSite S) :
    (productBaseChangeIso f X).hom.left ≫ pullback.fst (projection X.left ≫ X.hom) f =
      map (pullback.fst X.hom f) := (productBaseChangeSquare f X).isoPullback_hom_fst

@[reassoc (attr := simp)] lemma productBaseChangeIso_snd (f : T ⟶ S) (X : SmoothSite S) :
    (productBaseChangeIso f X).hom.left ≫ pullback.snd (projection X.left ≫ X.hom) f =
      projection (pullback X.hom f) ≫ pullback.snd X.hom f :=
  (productBaseChangeSquare f X).isoPullback_hom_snd

/-- Product recovery respects the unit comparison of geometric base change. -/
lemma productBaseChangeIso_id (X : SmoothSite S) :
    (productBaseChangeIso (𝟙 S) X).hom ≫ (SmoothSite.baseChangeId S).hom.app (productObject X) =
      (productFunctor S).map ((SmoothSite.baseChangeId S).hom.app X) := by
  apply MorphismProperty.Over.Hom.ext
  exact productBaseChangeIso_fst (𝟙 S) X

/-- Product recovery commutes with the native composition comparison. -/
lemma productBaseChangeIso_comp (f : T ⟶ S) (g : Y ⟶ T) (X : SmoothSite S) :
    (productFunctor Y).map ((SmoothSite.baseChangeComp f g).hom.app X) ≫
      (productBaseChangeIso g ((SmoothSite.baseChange f).obj X)).hom ≫
        (SmoothSite.baseChange g).map (productBaseChangeIso f X).hom =
    (productBaseChangeIso (g ≫ f) X).hom ≫
      (SmoothSite.baseChangeComp f g).hom.app (productObject X) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp [productFunctor, SmoothSite.baseChange, SmoothSite.baseChangeComp,
        productBaseChangeIso, productObject, SmoothSite.mk, Category.assoc]
    rw [← map_comp, ← map_comp]
    congr 1
    simp
  · simp [productFunctor, SmoothSite.baseChange, SmoothSite.baseChangeComp,
      productBaseChangeIso, productObject, SmoothSite.mk, Category.assoc, map]

/-- The affine line over a test scheme is a product with the interval over the base.
This applies without an affineness assumption on the test scheme. -/
lemma product_square (f : X ⟶ S) :
    IsPullback (projection X) (map f) f (projection S) := (isPullback_map f).flip

@[reassoc] lemma zero_naturality (f : T ⟶ S) : zero T ≫ map f = f ≫ zero S := by
  rw [zero, map_ofSection, zero, ofSection_naturality]
  simp
@[reassoc] lemma one_naturality (f : T ⟶ S) : one T ≫ map f = f ≫ one S := by
  rw [one, map_ofSection, one, ofSection_naturality]
  simp

@[reassoc] lemma multiply_zero_left (f : X ⟶ S) (a : Γ(X, ⊤)) :
    pairSections f 0 a ≫ multiply S = ofSection f 0 := by simp [multiply_sections]
@[reassoc] lemma multiply_zero_right (f : X ⟶ S) (a : Γ(X, ⊤)) :
    pairSections f a 0 ≫ multiply S = ofSection f 0 := by simp [multiply_sections]
@[reassoc] lemma multiply_one_left (f : X ⟶ S) (a : Γ(X, ⊤)) :
    pairSections f 1 a ≫ multiply S = ofSection f a := by simp [multiply_sections]
@[reassoc] lemma multiply_one_right (f : X ⟶ S) (a : Γ(X, ⊤)) :
    pairSections f a 1 ≫ multiply S = ofSection f a := by simp [multiply_sections]
lemma multiply_comm (f : X ⟶ S) (a b : Γ(X, ⊤)) :
    pairSections f a b ≫ multiply S = pairSections f b a ≫ multiply S := by
  simp [multiply_sections, mul_comm]
lemma multiply_assoc (f : X ⟶ S) (a b c : Γ(X, ⊤)) :
    pairSections f ((pairSections f a b ≫ multiply S).appTop (coordinate S)) c ≫ multiply S =
    pairSections f a ((pairSections f b c ≫ multiply S).appTop (coordinate S)) ≫ multiply S := by
  simp only [multiply_sections, ofSection_coordinate, mul_assoc]

/-- Base change on pairs, constructed from the two native line maps. -/
def pairMap (f : T ⟶ S) : Pair T ⟶ Pair S :=
  pullback.map _ _ _ _ (map f) (map f) f (by simp [map]) (by simp [map])

@[reassoc] lemma pairMap_sections (f : T ⟶ S) (g : X ⟶ T) (a b : Γ(X, ⊤)) :
    pairSections g a b ≫ pairMap f = pairSections (g ≫ f) a b := by
  apply pullback.hom_ext <;> simp [pairMap, pairSections, map_ofSection]

/-- Recover any line-valued morphism from its structural map and coordinate. -/
@[simp] lemma ofSection_appTop (a : X ⟶ Line S) :
    ofSection (a ≫ projection S) (a.appTop (coordinate S)) = a :=
  congrArg Subtype.val ((sectionEquiv (a ≫ projection S)).left_inv ⟨a, rfl⟩)

lemma pairSections_coordinates (S : Scheme.{u}) :
    pairSections (pullback.fst (projection S) (projection S) ≫ projection S)
      ((pullback.fst (projection S) (projection S)).appTop (coordinate S))
      ((pullback.snd (projection S) (projection S)).appTop (coordinate S)) = 𝟙 (Pair S) := by
  apply pullback.hom_ext
  · simp [pairSections]
  · simpa only [pairSections, pullback.lift_snd, Category.id_comp,
      pullback.condition] using ofSection_appTop (pullback.snd (projection S) (projection S))

/-- Native multiplication commutes with arbitrary change of base. -/
@[reassoc] lemma multiply_naturality (f : T ⟶ S) :
    multiply T ≫ map f = pairMap f ≫ multiply S := by
  have h := congrArg (fun k ↦ k ≫ multiply S)
    (pairMap_sections f (pullback.fst (projection T) (projection T) ≫ projection T)
      ((pullback.fst (projection T) (projection T)).appTop (coordinate T))
      ((pullback.snd (projection T) (projection T)).appTop (coordinate T)))
  rw [pairSections_coordinates, Category.id_comp, multiply_sections] at h
  rw [h]
  exact map_ofSection _ _ _

/-- Pair transport respects identity and composition before any localization. -/
@[simp] lemma pairMap_id (S : Scheme.{u}) : pairMap (𝟙 S) = 𝟙 (Pair S) := by
  apply pullback.hom_ext <;> simp [pairMap]

@[reassoc] lemma pairMap_comp (f : T ⟶ S) (g : X ⟶ T) :
    pairMap (g ≫ f) = pairMap g ≫ pairMap f := by
  apply pullback.hom_ext <;> simp [pairMap]

/-- On a generic (possibly nonaffine) site object, the same native multiplication
commutes with its arbitrary geometric pullback. -/
@[reassoc] lemma productContraction_baseChange (f : T ⟶ S) (X : SmoothSite S) :
    multiply (pullback X.hom f) ≫ map (pullback.fst X.hom f) =
      pairMap (pullback.fst X.hom f) ≫ multiply X.left :=
  multiply_naturality _

/-- The two insertions into the contraction parameter. -/
def atZero (S : Scheme.{u}) : Line S ⟶ Pair S := pairSections (projection S) (coordinate S) 0
def atOne (S : Scheme.{u}) : Line S ⟶ Pair S := pairSections (projection S) (coordinate S) 1

lemma of_coordinate (S : Scheme.{u}) : ofSection (projection S) (coordinate S) = 𝟙 (Line S) := by
  apply AffineSpace.hom_ext
  · simp
  · intro i; cases i; simp

/-- Multiplication contracts the relative affine line to its zero section. -/
@[reassoc] lemma contraction_zero (S : Scheme.{u}) :
    atZero S ≫ multiply S = projection S ≫ zero S := by
  simp [atZero, multiply_sections, zero, ofSection_naturality]
@[reassoc] lemma contraction_one (S : Scheme.{u}) :
    atOne S ≫ multiply S = 𝟙 (Line S) := by
  simp [atOne, multiply_sections, of_coordinate]

/-- The zero section remains fixed throughout the contraction. -/
@[reassoc] lemma contraction_fixes_zero (f : X ⟶ S) (t : Γ(X, ⊤)) :
    pairSections f 0 t ≫ multiply S = f ≫ zero S := by
  simp [multiply_sections, zero, ofSection_naturality]

/-- Over a base with nontrivial global functions the two endpoints differ. -/
lemma zero_ne_one (S : Scheme.{u}) (h : (0 : Γ(S, ⊤)) ≠ 1) : zero S ≠ one S := by
  intro e
  apply h
  simpa [zero, one] using congrArg (fun a ↦ a.appTop (coordinate S)) e

/-- The interval projection is not already an isomorphism on such a base. -/
lemma projection_not_isIso (S : Scheme.{u}) (h : (0 : Γ(S, ⊤)) ≠ 1) :
    ¬ IsIso (projection S) := by
  intro hi
  exact zero_ne_one S h ((cancel_mono (projection S)).mp (by simp))

/-- A nontrivial affine ring supplies the endpoint obstruction through its native Γ–Spec iso. -/
lemma spec_zero_ne_one (R : CommRingCat.{u}) [Nontrivial R] :
    zero (Spec R) ≠ one (Spec R) := by
  apply zero_ne_one
  intro e
  have h := congrArg (fun a ↦ (Scheme.ΓSpecIso R).hom a) e
  simpa using h

lemma spec_projection_not_isIso (R : CommRingCat.{u}) [Nontrivial R] :
    ¬ IsIso (projection (Spec R)) := by
  intro hi
  exact spec_zero_ne_one R ((cancel_mono (projection (Spec R))).mp (by simp))

/-- Empty bases remain valid: the interval projection is then an isomorphism. -/
lemma empty_projection_isIso (S : Scheme.{u}) [IsEmpty S] : IsIso (projection S) := inferInstance
end AlgebraicGeometry.Motivic.RelativeAffineLine

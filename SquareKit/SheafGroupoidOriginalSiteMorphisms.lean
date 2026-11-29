import SquareKit.SheafGroupoidOriginalSiteNative

/-! Gluing equivariant bundle maps over original covering sieves. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.OriginalSite.Descent
open CategoryTheory Opposite CategoryTheory.Bicategory
universe u v a b
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G : Operations J} [G.Laws]

theorem descentHom_pullHom {U : C} {ι : Type*} {X : ι → C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a,b}) (f : ∀ i, X i ⟶ U)
    {P Q : F.obj (.mk (op U))}
    (h : (F.toDescentData f).obj P ⟶ (F.toDescentData f).obj Q)
    {Y : C} (q : Y ⟶ U) (i j : ι) (k : Y ⟶ X i) (l : Y ⟶ X j)
    (hk : k ≫ f i = q) (hl : l ≫ f j = q) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) (h.hom i) k q q hk hk =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) (h.hom j) l q q hl hl := by
  exact ((Pseudofunctor.DescentData.subtypeCompatibleHomEquiv F f).symm h).property
    i j (Over.mk q) (Over.homMk k hk) (Over.homMk l hl) (by ext; exact hk.trans hl.symm)


variable {U : C} {R : Sieve U}
variable {P Q : Bundle.Principal G ((sectionParameter J).obj U)}

abbrev CanonicalHom :=
  ((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).obj P ⟶
    ((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).obj Q

theorem canonicalHom_restrict (h : CanonicalHom (R := R) (P := P) (Q := Q))
    {V W : C} (f : V ⟶ U) (hf : R f) (k : W ⟶ V) (q : W ⟶ U) (hq : R q)
    (hk : k ≫ f = q) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (h.hom (index R f hf)) k q q hk hk = h.hom (index R q hq) := by
  have hc := descentHom_pullHom (pseudofunctor G)
    (fun i : R.arrows.category => i.obj.hom) h q
    (index R f hf) (index R q hq) k (𝟙 W) hk (Category.id_comp _)
  apply hc.trans
  exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom_id (F := pseudofunctor G)
    (M₁ := P) (M₂ := Q) (f₁ := q) (f₂ := q) (h.hom (index R q hq))

def canonicalHomValue (h : CanonicalHom (R := R) (P := P) (Q := Q))
    (x : (parameter R G.objects).Elements) :
    fiber P x.val.1.val ⟨x.val.2⟩ → fiber Q x.val.1.val ⟨x.val.2⟩ :=
  evaluate (h.hom (index R x.val.1.val x.val.1.property)) ⟨x.val.2⟩

theorem canonicalHomValue_natural (h : CanonicalHom (R := R) (P := P) (Q := Q))
    {x y : (parameter R G.objects).Elements} (k : x ⟶ y)
    (p : fiber P x.val.1.val ⟨x.val.2⟩) :
    fiberRestriction Q k.hom.unop (congrArg (fun z => z.1.val) k.map_val)
      ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val) (canonicalHomValue h x p) =
    canonicalHomValue h y
      (fiberRestriction P k.hom.unop (congrArg (fun z => z.1.val) k.map_val)
        ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val) p) := by
  unfold canonicalHomValue
  erw [evaluate_natural (h.hom (index R x.val.1.val x.val.1.property)) k.hom.unop
    y.val.1.val y.val.1.val (congrArg (fun z => z.1.val) k.map_val)
    (congrArg (fun z => z.1.val) k.map_val),
    canonicalHom_restrict h x.val.1.val x.val.1.property k.hom.unop y.val.1.val
      y.val.1.property (congrArg (fun z => z.1.val) k.map_val)]
  rfl

def canonicalHomFamily (h : CanonicalHom (R := R) (P := P) (Q := Q)) :
    (parameterMap R G.objects).mapElements ⋙ P.family.family ⟶
      (parameterMap R G.objects).mapElements ⋙ Q.family.family where
  app x := ↾fun p => (parameterFiberEquiv Q x).symm
    (canonicalHomValue h x (parameterFiberEquiv P x p))
  naturality x y k := by
    ext p
    apply (parameterFiberEquiv Q y).injective
    change parameterFiberEquiv Q y
      ((parameterFiberEquiv Q y).symm (canonicalHomValue h y
        (parameterFiberEquiv P y (P.family.family.map
          ((parameterMap R G.objects).mapElements.map k) p)))) =
      parameterFiberEquiv Q y (Q.family.family.map
        ((parameterMap R G.objects).mapElements.map k)
        ((parameterFiberEquiv Q x).symm (canonicalHomValue h x (parameterFiberEquiv P x p))))
    rw [Equiv.apply_symm_apply, parameterFiberEquiv_natural, parameterFiberEquiv_natural,
      Equiv.apply_symm_apply]
    exact (canonicalHomValue_natural h k (parameterFiberEquiv P x p)).symm

def canonicalSheafMap (hR : R ∈ J U) (h : CanonicalHom (R := R) (P := P) (Q := Q)) :
    SplitSheaf.elementSheaf P.family ⟶ SplitSheaf.elementSheaf Q.family :=
  (parameterSheafEquivalence R G.objects hR).inverse.preimage
    ⟨Functor.whiskerLeft (opOpEquivalence (parameter R G.objects).Elements).functor
      (canonicalHomFamily h)⟩

def canonicalFamilyMap (hR : R ∈ J U) (h : CanonicalHom (R := R) (P := P) (Q := Q)) :
    P.family.family ⟶ Q.family.family :=
  Functor.whiskerLeft
    (opOpEquivalence (Bundle.base G ((sectionParameter J).obj U)).obj.Elements).inverse
    (canonicalSheafMap hR h).hom

theorem canonicalFamilyMap_local (hR : R ∈ J U)
    (h : CanonicalHom (R := R) (P := P) (Q := Q)) (x : (parameter R G.objects).Elements) :
    (canonicalFamilyMap hR h).app ((parameterMap R G.objects).mapElements.obj x) =
      (canonicalHomFamily h).app x := by
  have he := (parameterSheafEquivalence R G.objects hR).inverse.map_preimage
    (show (parameterSheafEquivalence R G.objects hR).inverse.obj
        (SplitSheaf.elementSheaf P.family) ⟶
      (parameterSheafEquivalence R G.objects hR).inverse.obj
        (SplitSheaf.elementSheaf Q.family) from
      ⟨Functor.whiskerLeft (opOpEquivalence (parameter R G.objects).Elements).functor
        (canonicalHomFamily h)⟩)
  exact congrArg (fun η => η.hom.app (op (op x))) he

theorem parameterFiberEquiv_act {V : C} (f : V ⟶ U) (hf : R f)
    (P : Bundle.Principal G ((sectionParameter J).obj U))
    {m n : G.Section (op V)} (a : m ⟶ n)
    (p : Bundle.Fiber G _ P.family (basePoint f) n) :
    parameterFiberEquiv P (parameterPoint f hf m) (P.act (basePoint f) a p) =
      P.act (((sectionParameter J).obj U).obj.elementsMk (op V) (sectionOfArrow f)) a
        (parameterFiberEquiv P (parameterPoint f hf n) p) :=
  vertical_act P (toSheafify_arrow f) a p

theorem canonicalFamilyMap_equivariant_local (hR : R ∈ J U)
    (h : CanonicalHom (R := R) (P := P) (Q := Q))
    {V : C} (f : V ⟶ U) (hf : R f) (m n : G.Section (op V)) (a : m ⟶ n)
    (p : Bundle.Fiber G _ P.family (basePoint f) n) :
    (canonicalFamilyMap hR h).app (Bundle.point G _ (basePoint f) m)
        (P.act (basePoint f) a p) =
      Q.act (basePoint f) a
        ((canonicalFamilyMap hR h).app (Bundle.point G _ (basePoint f) n) p) := by
  have hm := canonicalFamilyMap_local hR h (parameterPoint f hf m)
  have hn := canonicalFamilyMap_local hR h (parameterPoint f hf n)
  change (canonicalFamilyMap hR h).app
    ((parameterMap R G.objects).mapElements.obj (parameterPoint f hf m)) _ = _
  erw [hm, hn]
  apply (parameterFiberEquiv Q (parameterPoint f hf m)).injective
  change parameterFiberEquiv Q (parameterPoint f hf m)
    ((parameterFiberEquiv Q (parameterPoint f hf m)).symm
      (canonicalHomValue h (parameterPoint f hf m)
        (parameterFiberEquiv P (parameterPoint f hf m) (P.act (basePoint f) a p)))) =
    parameterFiberEquiv Q (parameterPoint f hf m)
      (Q.act (basePoint f) a
        ((parameterFiberEquiv Q (parameterPoint f hf n)).symm
          (canonicalHomValue h (parameterPoint f hf n)
            (parameterFiberEquiv P (parameterPoint f hf n) p))))
  rw [Equiv.apply_symm_apply, parameterFiberEquiv_act, parameterFiberEquiv_act,
    Equiv.apply_symm_apply]
  exact evaluate_equivariant (h.hom (index R f hf)) a _

theorem map_equivariant_of_covering_basePoints
    (hR : R ∈ J U)
    {P Q : Bundle.Principal G ((sectionParameter J).obj U)} (α : P.family.family ⟶ Q.family.family)
    (h : ∀ {W : C} (f : W ⟶ U) (_hf : R f) (m n : G.Section (op W)) (a : m ⟶ n)
      (p : Bundle.Fiber G _ P.family (basePoint f) n),
      α.app (Bundle.point G _ (basePoint f) m) (P.act (basePoint f) a p) =
        Q.act (basePoint f) a (α.app (Bundle.point G _ (basePoint f) n) p))
    (x : ((sectionParameter J).obj U).obj.Elements) {m n : G.Section x.obj}
    (a : m ⟶ n) (p : Bundle.Fiber G _ P.family x n) :
    α.app (Bundle.point G _ x m) (P.act x a p) =
      Q.act x a (α.app (Bundle.point G _ x n) p) := by
  let := parameterMap_isLocallySurjective R G.objects hR
  apply SplitSheafDescent.fiber_ext Q.family (Bundle.point G _ x m)
    (Presheaf.imageSieve (parameterMap R G.objects) (x.val, m.val))
    (Presheaf.imageSieve_mem J (parameterMap R G.objects)
      (show (Bundle.base G ((sectionParameter J).obj U)).obj.obj x.obj from (x.val, m.val)))
  intro W k hk
  obtain ⟨y, hy⟩ := hk
  have hf := congrArg Prod.fst hy
  let xk := ((sectionParameter J).obj U).obj.elementsMk (op W)
    (((sectionParameter J).obj U).obj.map k.op x.val)
  let l : x ⟶ xk := Functor.Elements.homMk k.op rfl
  change Q.family.family.map (Bundle.pointArrow G _ l m) _ =
    Q.family.family.map (Bundle.pointArrow G _ l m) _
  rw [← NatTrans.naturality_apply α (Bundle.pointArrow G _ l m), P.natural, Q.natural,
    ← NatTrans.naturality_apply α (Bundle.pointArrow G _ l n)]
  let Φ (s : ((sectionParameter J).obj U).obj.obj (op W)) : Prop :=
    ∀ p : Bundle.Fiber G _ P.family (((sectionParameter J).obj U).obj.elementsMk (op W) s)
        (n.restrict G k.op),
      α.app (Bundle.point G _ (((sectionParameter J).obj U).obj.elementsMk (op W) s)
          (m.restrict G k.op))
        (P.act (((sectionParameter J).obj U).obj.elementsMk (op W) s)
          ((G.sectionRestriction k.op).map a) p) =
      Q.act (((sectionParameter J).obj U).obj.elementsMk (op W) s)
        ((G.sectionRestriction k.op).map a)
        (α.app (Bundle.point G _ (((sectionParameter J).obj U).obj.elementsMk (op W) s)
          (n.restrict G k.op)) p)
  have hl : Φ ((toSheafify J (uliftYoneda.{u}.obj U)).app (op W) ⟨y.1.val⟩) :=
    h y.1.val y.1.property (m.restrict G k.op) (n.restrict G k.op) ((G.sectionRestriction k.op).map a)
  exact (Eq.mp (congrArg Φ hf) hl) _

def canonicalMap (hR : R ∈ J U) (h : CanonicalHom (R := R) (P := P) (Q := Q)) : P ⟶ Q where
  hom := canonicalFamilyMap hR h
  equivariant x _m _n a p :=
    map_equivariant_of_covering_basePoints hR (canonicalFamilyMap hR h)
      (fun f hf m n a p => canonicalFamilyMap_equivariant_local hR h f hf m n a p) x a p

theorem evaluate_reindexMap (α : P ⟶ Q) {V : C} (f : V ⟶ U)
    (m : G.Section (op V)) (p : fiber P f m) :
    evaluate (α.reindex ((sectionParameter J).map f)) m p =
      α.hom.app (Bundle.point G _
        (((sectionParameter J).obj U).obj.elementsMk (op V) (sectionOfArrow f)) m) p := by
  unfold evaluate
  change Q.family.family.map (ElementFamilies.vertical _ (genericPairEq f m))
    (α.hom.app _ (P.family.family.map (ElementFamilies.vertical _ (genericPairEq f m).symm) p)) = _
  rw [← NatTrans.naturality_apply α.hom (ElementFamilies.vertical _ (genericPairEq f m))]
  change α.hom.app _ (P.family.family.map (ElementFamilies.vertical _ (genericPairEq f m))
    (P.family.family.map (ElementFamilies.vertical _ (genericPairEq f m).symm) p)) = _
  congr 1
  rw [← ConcreteCategory.comp_apply, ← P.family.family.map_comp]
  have hv : ElementFamilies.vertical (Bundle.base G ((sectionParameter J).obj U)).obj
      (genericPairEq f m).symm ≫ ElementFamilies.vertical _ (genericPairEq f m) = 𝟙 _ := by
    apply Functor.Elements.hom_ext
    exact Category.id_comp _
  rw [hv, P.family.family.map_id]
  rfl

theorem canonicalMap_evaluate (hR : R ∈ J U)
    (h : CanonicalHom (R := R) (P := P) (Q := Q))
    {V : C} (f : V ⟶ U) (hf : R f) (m : G.Section (op V)) (p : fiber P f m) :
    evaluate ((canonicalMap hR h).reindex ((sectionParameter J).map f)) m p =
      evaluate (h.hom (index R f hf)) m p := by
  obtain ⟨p₀, rfl⟩ := (parameterFiberEquiv P (parameterPoint f hf m)).surjective p
  rw [evaluate_reindexMap]
  have hn := NatTrans.naturality_apply (canonicalFamilyMap hR h)
    (ElementFamilies.vertical (Bundle.base G ((sectionParameter J).obj U)).obj
      (show ((basePoint f).val, m.val) = (sectionOfArrow f, m.val) from
        Prod.ext (toSheafify_arrow f) rfl)) p₀
  change (canonicalFamilyMap hR h).app _ (parameterFiberEquiv P (parameterPoint f hf m) p₀) = _
  change _ = parameterFiberEquiv Q (parameterPoint f hf m)
    ((canonicalFamilyMap hR h).app ((parameterMap R G.objects).mapElements.obj
      (parameterPoint f hf m)) p₀) at hn
  erw [hn, canonicalFamilyMap_local]
  exact (parameterFiberEquiv Q (parameterPoint f hf m)).apply_symm_apply _

theorem canonicalMap_restrict (hR : R ∈ J U)
    (h : CanonicalHom (R := R) (P := P) (Q := Q)) {V : C} (f : V ⟶ U) (hf : R f) :
    (canonicalMap hR h).reindex ((sectionParameter J).map f) = h.hom (index R f hf) := by
  apply evaluate_ext (P := P) (Q := Q) (f := f) (g := f)
  intro W k m p
  have ha := canonicalHom_restrict
    (((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).map
      (canonicalMap hR h)) f hf k (k ≫ f) (R.downward_closed hf k) rfl
  have hb := canonicalHom_restrict h f hf k (k ≫ f) (R.downward_closed hf k) rfl
  exact (congrArg (fun a => evaluate a m p) ha).trans
    ((canonicalMap_evaluate hR h (k ≫ f) (R.downward_closed hf k) m p).trans
      (congrArg (fun a => evaluate a m p) hb).symm)

theorem parameterFiberEquiv_map (α : P ⟶ Q) (x : (parameter R G.objects).Elements)
    (p : P.family.family.obj ((parameterMap R G.objects).mapElements.obj x)) :
    parameterFiberEquiv Q x (α.hom.app ((parameterMap R G.objects).mapElements.obj x) p) =
      α.hom.app (Bundle.point G _
        (((sectionParameter J).obj U).obj.elementsMk x.obj (sectionOfArrow x.val.1.val))
        ⟨x.val.2⟩) (parameterFiberEquiv P x p) :=
  (NatTrans.naturality_apply α.hom (ElementFamilies.vertical _
    (show ((parameterMap R G.objects).app x.obj x.val) =
        (sectionOfArrow x.val.1.val, x.val.2) from
      Prod.ext (toSheafify_arrow x.val.1.val) rfl)) p).symm

theorem map_ext_of_covering_restrictions (hR : R ∈ J U) (α β : P ⟶ Q)
    (h : ∀ {V : C} (f : V ⟶ U) (_hf : R f),
      α.reindex ((sectionParameter J).map f) = β.reindex ((sectionParameter J).map f)) : α = β := by
  let a : SplitSheaf.elementSheaf P.family ⟶ SplitSheaf.elementSheaf Q.family :=
    ⟨Functor.whiskerLeft (opOpEquivalence (Bundle.base G ((sectionParameter J).obj U)).obj.Elements).functor α.hom⟩
  let b : SplitSheaf.elementSheaf P.family ⟶ SplitSheaf.elementSheaf Q.family :=
    ⟨Functor.whiskerLeft (opOpEquivalence (Bundle.base G ((sectionParameter J).obj U)).obj.Elements).functor β.hom⟩
  let E := parameterSheafEquivalence R G.objects hR
  have hab : E.inverse.map a = E.inverse.map b := by
    ext x p
    let y := x.unop.unop
    apply (parameterFiberEquiv Q y).injective
    change parameterFiberEquiv Q y (α.hom.app _ p) = parameterFiberEquiv Q y (β.hom.app _ p)
    rw [parameterFiberEquiv_map, parameterFiberEquiv_map]
    have he := congrArg (fun z => evaluate z ⟨y.val.2⟩ (parameterFiberEquiv P y p))
      (h y.val.1.val y.val.1.property)
    rw [evaluate_reindexMap, evaluate_reindexMap] at he
    exact he
  have he : a = b := E.inverse.map_injective hab
  apply Bundle.Map.ext
  apply NatTrans.ext
  funext x
  exact congrArg (fun η => η.hom.app (op (op x))) he

def descentFullyFaithful (hR : R ∈ J U) :
    ((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).FullyFaithful where
  preimage := canonicalMap hR
  map_preimage h := by
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact canonicalMap_restrict hR h i.obj.hom i.property
  preimage_map α := by
    apply map_ext_of_covering_restrictions hR
    intro V f hf
    exact canonicalMap_restrict hR _ f hf

end SquareKit.SheafGroupoid.OriginalSite.Descent

namespace SquareKit.SheafGroupoid.OriginalSite
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (G : Operations J) [G.Laws]

/-- Equivariant bundle maps glue uniquely on every original covering sieve. -/
theorem isPrestack : (pseudofunctor G).IsPrestack J :=
  Pseudofunctor.IsPrestack.of_isPrestackFor (fun _ _ hR => ⟨⟨Descent.descentFullyFaithful hR⟩⟩)

/-- Principal bundles form a native stack on the original site, for arbitrary covers. -/
theorem isStack : (pseudofunctor G).IsStack J where
  toIsPrestack := isPrestack G
  essSurj_of_sieve _ hR := Descent.descent_essSurj hR

/-- Actual full faithfulness of the regular unit gives represented arrow descent. -/
theorem presentation_isPrestack : (presentation G).IsPrestack J := by
  let := isPrestack G
  exact StackObjectPropertyDescent.isPrestack_of_fullyFaithful
    (unit G) (unitFullyFaithful G) J

end SquareKit.SheafGroupoid.OriginalSite


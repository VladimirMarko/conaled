import SquareKit.SheafGroupoidOriginalSitePrincipal

/-! Recovery of the original bundles from the descended principal bundle. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.OriginalSite.Descent
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G : Operations J} [G.Laws]

theorem toSheafify_arrow {U V : C} (f : V ⟶ U) :
    (toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨f⟩ = sectionOfArrow (J := J) f := by
  have hid : sectionOfArrow (J := J) (𝟙 U) =
      (toSheafify J (uliftYoneda.{u}.obj U)).app (op U) ⟨𝟙 U⟩ := by
    unfold sectionOfArrow
    rw [(sectionParameter J).map_id]
    change uliftYonedaEquiv ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _ (𝟙 _)) = _
    rw [Adjunction.homEquiv_id]
    rfl
  have h := NatTrans.naturality_apply (toSheafify J (uliftYoneda.{u}.obj U)) f.op
    (show (uliftYoneda.{u}.obj U).obj (op U) from ⟨𝟙 U⟩)
  change (toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨f ≫ 𝟙 U⟩ =
    ((sectionParameter J).obj U).obj.map f.op
      ((toSheafify J (uliftYoneda.{u}.obj U)).app (op U) ⟨𝟙 U⟩) at h
  rw [Category.comp_id, ← hid, restrict_sectionOfArrow, Category.comp_id] at h
  exact h

variable {U V : C} {R : Sieve U}

/-- Compose every presented arrow with a fixed member of the covering sieve. -/
def parameterCompose (f : V ⟶ U) (hf : R f) (A : Sheaf J (Type (max u v))) :
    parameter (⊤ : Sieve V) A ⟶ parameter R A where
  app W := TypeCat.ofHom fun x => (⟨x.1.val ≫ f, R.downward_closed hf x.1.val⟩, x.2)
  naturality W T k := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((⟨(k.unop ≫ x.1.val) ≫ f, _⟩ : {g : T.unop ⟶ U // R g}), _) =
      ((⟨k.unop ≫ x.1.val ≫ f, _⟩ : {g : T.unop ⟶ U // R g}), _)
    apply Prod.ext
    · exact Subtype.ext (Category.assoc _ _ _)
    · rfl

omit [G.Laws] in
theorem parameterCompose_map (f : V ⟶ U) (hf : R f) :
    parameterMap (⊤ : Sieve V) G.objects ≫ (Bundle.baseMap ((sectionParameter J).map f)).hom =
      parameterCompose f hf G.objects ≫ parameterMap R G.objects := by
  ext W x
  change (((sectionParameter J).map f).hom.app W
      ((toSheafify J (uliftYoneda.{u}.obj V)).app W ⟨x.1.val⟩), x.2) =
    ((toSheafify J (uliftYoneda.{u}.obj U)).app W ⟨x.1.val ≫ f⟩, x.2)
  rw [toSheafify_arrow, toSheafify_arrow, map_sectionOfArrow]


def refinementTransition (D : Data (G := G) R) (f : V ⟶ U) (hf : R f)
    (x : (parameter (⊤ : Sieve V) G.objects).Elements) :
    Bundle.reindex (D.obj (index R f hf)) ((sectionParameter J).map x.val.1.val) ⟶
      Bundle.reindex (localBundle D ((parameterCompose f hf G.objects).mapElements.obj x))
        ((sectionParameter J).map (𝟙 x.obj.unop)) :=
  D.hom (x.val.1.val ≫ f) x.val.1.val (𝟙 _)
    (i₁ := index R f hf) (i₂ := index R (x.val.1.val ≫ f) (R.downward_closed hf x.val.1.val))
    rfl (Category.id_comp _)

theorem refinementTransition_comp (D : Data (G := G) R) (f : V ⟶ U) (hf : R f)
    {x y : (parameter (⊤ : Sieve V) G.objects).Elements} (k : x ⟶ y) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (refinementTransition D f hf x) k.hom.unop y.val.1.val k.hom.unop
      (congrArg (fun a => a.1.val) k.map_val) (Category.comp_id _) ≫
        localTransition D ((parameterCompose f hf G.objects).mapElements.map k) =
      refinementTransition D f hf y := by
  let k' := (parameterCompose f hf G.objects).mapElements.map k
  unfold refinementTransition localTransition
  erw [D.pullHom_hom k.hom.unop (x.val.1.val ≫ f) (y.val.1.val ≫ f)
    (congrArg (fun a => a.1.val) k'.map_val)
    (i₁ := index R f hf) (i₂ := index R (x.val.1.val ≫ f) (R.downward_closed hf x.val.1.val))
    x.val.1.val (𝟙 _) rfl (Category.id_comp _)
    y.val.1.val k.hom.unop (congrArg (fun a => a.1.val) k.map_val) (Category.comp_id _)]
  exact D.hom_comp (y.val.1.val ≫ f)
    (i₁ := index R f hf) (i₂ := index R (x.val.1.val ≫ f) (R.downward_closed hf x.val.1.val))
    (i₃ := index R (y.val.1.val ≫ f) (R.downward_closed hf y.val.1.val))
    y.val.1.val k.hom.unop (𝟙 _) rfl
    (congrArg (fun a => a.1.val) k'.map_val) (Category.id_comp _)

theorem refineValue_natural (D : Data (G := G) R) (f : V ⟶ U) (hf : R f)
    {x y : (parameter (⊤ : Sieve V) G.objects).Elements} (k : x ⟶ y)
    (p : fiber (D.obj (index R f hf)) x.val.1.val ⟨x.val.2⟩) :
    localRestriction D ((parameterCompose f hf G.objects).mapElements.map k)
      (refineValue D f hf x.val.1.val ⟨x.val.2⟩ p) =
    refineValue D f hf y.val.1.val ⟨y.val.2⟩
      (fiberRestriction (D.obj (index R f hf)) k.hom.unop
        (congrArg (fun a => a.1.val) k.map_val) ⟨x.val.2⟩ ⟨y.val.2⟩
        (congrArg Prod.snd k.map_val) p) := by
  change evaluate (localTransition D ((parameterCompose f hf G.objects).mapElements.map k))
    ⟨y.val.2⟩ (fiberRestriction _ k.hom.unop (Category.comp_id _)
      ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val)
      (evaluate (refinementTransition D f hf x) ⟨x.val.2⟩ p)) =
    evaluate (refinementTransition D f hf y) ⟨y.val.2⟩ _
  erw [evaluate_natural (refinementTransition D f hf x) k.hom.unop
    y.val.1.val k.hom.unop (congrArg (fun a => a.1.val) k.map_val) (Category.comp_id _)]
  rw [← evaluate_comp, refinementTransition_comp]


def familyTransport (F : Cᵒᵖ ⥤ Type (max u v)) (A : F.Elements ⥤ Type (max u v))
    {W : Cᵒᵖ} {x y : F.obj W} (h : x = y) :
    A.obj (F.elementsMk W x) ≃ A.obj (F.elementsMk W y) where
  toFun := A.map (ElementFamilies.vertical F h)
  invFun := A.map (ElementFamilies.vertical F h.symm)
  left_inv p := by subst y; simp only [ElementFamilies.vertical_rfl, A.map_id, types_id_apply]
  right_inv p := by subst y; simp only [ElementFamilies.vertical_rfl, A.map_id, types_id_apply]

def parameterFiberEquiv (P : Bundle.Principal G ((sectionParameter J).obj U))
    (x : (parameter R G.objects).Elements) :
    P.family.family.obj ((parameterMap R G.objects).mapElements.obj x) ≃
      fiber P x.val.1.val ⟨x.val.2⟩ :=
  familyTransport _ P.family.family (show
    ((parameterMap R G.objects).app x.obj x.val) = (sectionOfArrow x.val.1.val, x.val.2) from
      Prod.ext (toSheafify_arrow x.val.1.val) rfl)

theorem parameterFiberEquiv_natural (P : Bundle.Principal G ((sectionParameter J).obj U))
    {x y : (parameter R G.objects).Elements} (k : x ⟶ y)
    (p : P.family.family.obj ((parameterMap R G.objects).mapElements.obj x)) :
    parameterFiberEquiv P y
      (P.family.family.map ((parameterMap R G.objects).mapElements.map k) p) =
    fiberRestriction P k.hom.unop (congrArg (fun a => a.1.val) k.map_val)
      ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val) (parameterFiberEquiv P x p) := by
  change P.family.family.map _ (P.family.family.map _ p) =
    P.family.family.map _ (P.family.family.map _ p)
  rw [← ConcreteCategory.comp_apply, ← P.family.family.map_comp,
    ← ConcreteCategory.comp_apply, ← P.family.family.map_comp]
  congr 2
  apply Functor.congr_map
  apply Functor.Elements.hom_ext
  change k.hom ≫ 𝟙 y.obj = (𝟙 x.obj) ≫ k.hom
  simp only [Category.comp_id, Category.id_comp]


def localRecoveryIso (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    (parameterMap (⊤ : Sieve V) G.objects).mapElements ⋙ (D.obj (index R f hf)).family.family ≅
      (parameterCompose f hf G.objects).mapElements ⋙ localFamily D :=
  NatIso.ofComponents (fun x => ((parameterFiberEquiv (D.obj (index R f hf)) x).trans
    (refineValue D f hf x.val.1.val ⟨x.val.2⟩)).toIso) (by
      intro x y k
      apply ConcreteCategory.hom_ext
      intro p
      change refineValue D f hf y.val.1.val ⟨y.val.2⟩
          (parameterFiberEquiv (D.obj (index R f hf)) y
            ((D.obj (index R f hf)).family.family.map
              ((parameterMap (⊤ : Sieve V) G.objects).mapElements.map k) p)) = _
      rw [parameterFiberEquiv_natural]
      exact (refineValue_natural D f hf k _).symm)

def recoveredFamilyIso (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    (parameterCompose f hf G.objects).mapElements ⋙ localFamily D ≅
      (parameterCompose f hf G.objects).mapElements ⋙
        (parameterMap R G.objects).mapElements ⋙ (descendedFamily hR D).family :=
  NatIso.ofComponents (fun x =>
    (recoveryAt hR D ((parameterCompose f hf G.objects).mapElements.obj x)).toIso) (by
      intro x y k
      apply ConcreteCategory.hom_ext
      intro p
      exact recoveryAt_natural hR D ((parameterCompose f hf G.objects).mapElements.map k) p)

def reindexedFamilyParameterIso (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) :
    (parameterMap (⊤ : Sieve V) G.objects).mapElements ⋙
      (Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f)).family.family ≅
    (parameterCompose f hf G.objects).mapElements ⋙
      (parameterMap R G.objects).mapElements ⋙ (descendedFamily hR D).family :=
  NatIso.ofComponents (fun x =>
    (familyTransport _ (descendedFamily hR D).family
      (congrArg (fun η : parameter (⊤ : Sieve V) G.objects ⟶
        (Bundle.base G ((sectionParameter J).obj U)).obj => η.app x.obj x.val)
          (parameterCompose_map (G := G) f hf))).toIso) (by
        intro x y k
        apply ConcreteCategory.hom_ext
        intro p
        change (descendedFamily hR D).family.map _ ((descendedFamily hR D).family.map _ p) =
          (descendedFamily hR D).family.map _ ((descendedFamily hR D).family.map _ p)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
        apply Functor.congr_map
        apply Functor.Elements.hom_ext
        change k.hom ≫ 𝟙 y.obj = (𝟙 x.obj) ≫ k.hom
        simp only [Category.comp_id, Category.id_comp])


def presentedRecoveryIso (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    (parameterMap (⊤ : Sieve V) G.objects).mapElements ⋙ (D.obj (index R f hf)).family.family ≅
      (parameterMap (⊤ : Sieve V) G.objects).mapElements ⋙
        (Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f)).family.family :=
  localRecoveryIso D f hf ≪≫ recoveredFamilyIso hR D f hf ≪≫
    (reindexedFamilyParameterIso hR D f hf).symm

/-- Recover the sheaf family over each original covering arrow. -/
def recoverySheafIso (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    SplitSheaf.elementSheaf (D.obj (index R f hf)).family ≅
      SplitSheaf.elementSheaf (Bundle.reindex (descendedPrincipal hR D)
        ((sectionParameter J).map f)).family :=
  (parameterSheafEquivalence (⊤ : Sieve V) G.objects (J.top_mem V)).inverse.preimageIso
    (ObjectProperty.isoMk _
      (Functor.isoWhiskerLeft (opOpEquivalence (parameter (⊤ : Sieve V) G.objects).Elements).functor
        (presentedRecoveryIso hR D f hf)))

def recoveryFamilyIso (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    (D.obj (index R f hf)).family.family ≅
      (Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f)).family.family :=
  Functor.isoWhiskerLeft
    (opOpEquivalence (Bundle.base G ((sectionParameter J).obj V)).obj.Elements).inverse
    ((sheafToPresheaf _ (Type (max u v))).mapIso (recoverySheafIso hR D f hf))

theorem recoveryFamilyIso_local (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) (x : (parameter (⊤ : Sieve V) G.objects).Elements) :
    (recoveryFamilyIso hR D f hf).hom.app ((parameterMap (⊤ : Sieve V) G.objects).mapElements.obj x) =
      (presentedRecoveryIso hR D f hf).hom.app x := by
  have h := (parameterSheafEquivalence (⊤ : Sieve V) G.objects (J.top_mem V)).inverse.map_preimage
    (show (parameterSheafEquivalence (⊤ : Sieve V) G.objects (J.top_mem V)).inverse.obj
        (SplitSheaf.elementSheaf (D.obj (index R f hf)).family) ⟶
      (parameterSheafEquivalence (⊤ : Sieve V) G.objects (J.top_mem V)).inverse.obj
        (SplitSheaf.elementSheaf (Bundle.reindex (descendedPrincipal hR D)
          ((sectionParameter J).map f)).family) from
      ⟨Functor.whiskerLeft (opOpEquivalence (parameter (⊤ : Sieve V) G.objects).Elements).functor
        (presentedRecoveryIso hR D f hf).hom⟩)
  exact congrArg (fun η => η.hom.app (op (op x))) h


theorem map_equivariant_of_basePoints
    {P Q : Bundle.Principal G ((sectionParameter J).obj V)} (α : P.family.family ⟶ Q.family.family)
    (h : ∀ {W : C} (f : W ⟶ V) (m n : G.Section (op W)) (a : m ⟶ n)
      (p : Bundle.Fiber G _ P.family (basePoint f) n),
      α.app (Bundle.point G _ (basePoint f) m) (P.act (basePoint f) a p) =
        Q.act (basePoint f) a (α.app (Bundle.point G _ (basePoint f) n) p))
    (x : ((sectionParameter J).obj V).obj.Elements) {m n : G.Section x.obj}
    (a : m ⟶ n) (p : Bundle.Fiber G _ P.family x n) :
    α.app (Bundle.point G _ x m) (P.act x a p) =
      Q.act x a (α.app (Bundle.point G _ x n) p) := by
  apply SplitSheafDescent.fiber_ext Q.family (Bundle.point G _ x m)
    (Presheaf.imageSieve (toSheafify J (uliftYoneda.{u}.obj V)) x.val)
    (Presheaf.imageSieve_mem J (toSheafify J (uliftYoneda.{u}.obj V)) x.val)
  intro W k hk
  obtain ⟨f,hf⟩ := hk
  let xk := ((sectionParameter J).obj V).obj.elementsMk (op W)
    (((sectionParameter J).obj V).obj.map k.op x.val)
  let l : x ⟶ xk := Functor.Elements.homMk k.op rfl
  change Q.family.family.map (Bundle.pointArrow G _ l m) _ =
    Q.family.family.map (Bundle.pointArrow G _ l m) _
  rw [← NatTrans.naturality_apply α (Bundle.pointArrow G _ l m), P.natural, Q.natural,
    ← NatTrans.naturality_apply α (Bundle.pointArrow G _ l n)]
  let Φ (s : ((sectionParameter J).obj V).obj.obj (op W)) : Prop :=
    ∀ p : Bundle.Fiber G _ P.family (((sectionParameter J).obj V).obj.elementsMk (op W) s)
        (n.restrict G k.op),
      α.app (Bundle.point G _ (((sectionParameter J).obj V).obj.elementsMk (op W) s)
          (m.restrict G k.op))
        (P.act (((sectionParameter J).obj V).obj.elementsMk (op W) s)
          ((G.sectionRestriction k.op).map a) p) =
      Q.act (((sectionParameter J).obj V).obj.elementsMk (op W) s)
        ((G.sectionRestriction k.op).map a)
        (α.app (Bundle.point G _ (((sectionParameter J).obj V).obj.elementsMk (op W) s)
          (n.restrict G k.op)) p)
  have hl : Φ ((toSheafify J (uliftYoneda.{u}.obj V)).app (op W) f) :=
    h f.down (m.restrict G k.op) (n.restrict G k.op) ((G.sectionRestriction k.op).map a)
  exact (Eq.mp (congrArg Φ hf) hl) _

omit [G.Laws] in
theorem basePoint_map {W : C} (f : V ⟶ U) (k : W ⟶ V) :
    ((sectionParameter J).map f).hom.app (op W)
      ((toSheafify J (uliftYoneda.{u}.obj V)).app (op W) ⟨k⟩) =
      (toSheafify J (uliftYoneda.{u}.obj U)).app (op W) ⟨k ≫ f⟩ := by
  rw [toSheafify_arrow, toSheafify_arrow, map_sectionOfArrow]

theorem presentedRecoveryIso_value (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) {W : C} (k : W ⟶ V) (m : G.Section (op W))
    (p : Bundle.Fiber G _ (D.obj (index R f hf)).family (basePoint k) m) :
    (presentedRecoveryIso hR D f hf).hom.app (parameterPoint k (show (⊤ : Sieve V) k from trivial) m) p =
      (descendedFamily hR D).family.map (ElementFamilies.vertical _
        (show ((toSheafify J (uliftYoneda.{u}.obj U)).app (op W) ⟨k ≫ f⟩, m.val) =
          (((sectionParameter J).map f).hom.app (op W) (basePoint k).val, m.val) from
            Prod.ext (basePoint_map f k).symm rfl))
        (recoveryAt hR D (parameterPoint (k ≫ f) (R.downward_closed hf k) m)
          (refineValue D f hf k m
            ((D.obj (index R f hf)).family.family.map (ElementFamilies.vertical _
              (show ((basePoint k).val, m.val) = (sectionOfArrow k, m.val) from
                Prod.ext (toSheafify_arrow k) rfl)) p))) := rfl


theorem refineValue_equivariant (D : Data (G := G) R) (f : V ⟶ U) (hf : R f)
    {W : C} (k : W ⟶ V) {m n : G.Section (op W)} (a : m ⟶ n)
    (p : fiber (D.obj (index R f hf)) k n) :
    refineValue D f hf k m
      ((D.obj (index R f hf)).act
        (((sectionParameter J).obj V).obj.elementsMk (op W) (sectionOfArrow k)) a p) =
    (localBundle D (parameterPoint (k ≫ f) (R.downward_closed hf k) n)).act
      (((sectionParameter J).obj W).obj.elementsMk (op W) (sectionOfArrow (𝟙 W))) a
      (refineValue D f hf k n p) :=
  evaluate_equivariant (D.hom (k ≫ f) k (𝟙 W)
    (i₁ := index R f hf) (i₂ := index R (k ≫ f) (R.downward_closed hf k))
    rfl (Category.id_comp _)) a p

theorem presentedRecoveryIso_equivariant (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) {W : C} (k : W ⟶ V) (m n : G.Section (op W))
    (a : m ⟶ n) (p : Bundle.Fiber G _ (D.obj (index R f hf)).family (basePoint k) n) :
    (presentedRecoveryIso hR D f hf).hom.app (parameterPoint k (show (⊤ : Sieve V) k from trivial) m)
      ((D.obj (index R f hf)).act (basePoint k) a p) =
    (Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f)).act (basePoint k) a
      ((presentedRecoveryIso hR D f hf).hom.app
        (parameterPoint k (show (⊤ : Sieve V) k from trivial) n) p) := by
  rw [presentedRecoveryIso_value, presentedRecoveryIso_value]
  erw [vertical_act (D.obj (index R f hf)) (toSheafify_arrow k)]
  rw [refineValue_equivariant]
  rw [← descendedAct_local_general hR D (k ≫ f) (R.downward_closed hf k)]
  exact vertical_act (descendedPrincipal hR D) (basePoint_map f k).symm a _

def recoveryMap (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    D.obj (index R f hf) ⟶ Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f) where
  hom := (recoveryFamilyIso hR D f hf).hom
  equivariant x m n a p := by
    apply map_equivariant_of_basePoints (recoveryFamilyIso hR D f hf).hom
    · intro W k m n a p
      have hm := recoveryFamilyIso_local hR D f hf
        (parameterPoint k (show (⊤ : Sieve V) k from trivial) m)
      have hn := recoveryFamilyIso_local hR D f hf
        (parameterPoint k (show (⊤ : Sieve V) k from trivial) n)
      change (recoveryFamilyIso hR D f hf).hom.app _ _ = _
      erw [hm, hn]
      exact presentedRecoveryIso_equivariant hR D f hf k m n a p

def recoveryIso (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) :
    D.obj (index R f hf) ≅ Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f) :=
  { hom := recoveryMap hR D f hf
    inv := (recoveryMap hR D f hf).inverse
    hom_inv_id := (recoveryMap hR D f hf).comp_inverse
    inv_hom_id := (recoveryMap hR D f hf).inverse_comp }


omit [G.Laws] in
theorem familyMap_ext_of_basePoints
    {P Q : SplitSheaf.Ty (Bundle.base G ((sectionParameter J).obj V))}
    (α β : P.family ⟶ Q.family)
    (h : ∀ {W : C} (k : W ⟶ V) (m : G.Section (op W))
      (p : Bundle.Fiber G _ P (basePoint k) m),
      α.app (Bundle.point G _ (basePoint k) m) p =
        β.app (Bundle.point G _ (basePoint k) m) p) : α = β := by
  let a : SplitSheaf.elementSheaf P ⟶ SplitSheaf.elementSheaf Q :=
    ⟨Functor.whiskerLeft (opOpEquivalence (Bundle.base G ((sectionParameter J).obj V)).obj.Elements).functor α⟩
  let b : SplitSheaf.elementSheaf P ⟶ SplitSheaf.elementSheaf Q :=
    ⟨Functor.whiskerLeft (opOpEquivalence (Bundle.base G ((sectionParameter J).obj V)).obj.Elements).functor β⟩
  let E := parameterSheafEquivalence (⊤ : Sieve V) G.objects (J.top_mem V)
  have hab : E.inverse.map a = E.inverse.map b := by
    ext x p
    exact h x.unop.unop.val.1.val ⟨x.unop.unop.val.2⟩ p
  have he : a = b := E.inverse.map_injective hab
  apply NatTrans.ext
  funext x
  exact congrArg (fun η => η.hom.app (op (op x))) he

end SquareKit.SheafGroupoid.OriginalSite.Descent

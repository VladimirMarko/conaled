import SquareKit.SheafGroupoidOriginalSiteDescent

/-! Equivariance of the original-site descent comparisons. -/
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

theorem vertical_act {X : Sheaf J (Type (max u v))} (P : Bundle.Principal G X)
    {U : Cᵒᵖ} {x y : X.obj.obj U} (h : x = y) {m n : G.Section U} (g : m ⟶ n)
    (p : Bundle.Fiber G X P.family (X.obj.elementsMk U x) n) :
    P.family.family.map (ElementFamilies.vertical _ (Prod.ext h (rfl : m.val = m.val)))
      (P.act (X.obj.elementsMk U x) g p) =
    P.act (X.obj.elementsMk U y) g
      (P.family.family.map (ElementFamilies.vertical _ (Prod.ext h (rfl : n.val = n.val))) p) := by
  subst y
  simp only [ElementFamilies.vertical_rfl, P.family.family.map_id, types_id_apply]

theorem evaluate_equivariant {V W U : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)}
    {f : U ⟶ V} {g : U ⟶ W}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g))
    {m n : G.Section (op U)} (a : m ⟶ n) (p : fiber P f n) :
    evaluate h m (P.act (((sectionParameter J).obj V).obj.elementsMk (op U)
      (sectionOfArrow f)) a p) =
    Q.act (((sectionParameter J).obj W).obj.elementsMk (op U) (sectionOfArrow g)) a
      (evaluate h n p) := by
  unfold evaluate
  rw [vertical_act P (map_generic f).symm]
  erw [h.equivariant]
  exact vertical_act Q (map_generic g) a _


theorem fiberRestriction_act {V U W : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V))
    {f : U ⟶ V} (k : W ⟶ U) {kf : W ⟶ V} (hkf : k ≫ f = kf)
    {m n : G.Section (op U)} (a : m ⟶ n) (p : fiber P f n) :
    fiberRestriction P k hkf m (m.restrict G k.op) rfl
      (P.act (((sectionParameter J).obj V).obj.elementsMk (op U) (sectionOfArrow f)) a p) =
    P.act (((sectionParameter J).obj V).obj.elementsMk (op W) (sectionOfArrow kf))
      ((G.sectionRestriction k.op).map a)
      (fiberRestriction P k hkf n (n.restrict G k.op) rfl p) := by
  exact P.natural (Functor.Elements.homMk
    (y := ((sectionParameter J).obj V).obj.elementsMk (op W) (sectionOfArrow kf)) k.op
    ((restrict_sectionOfArrow (J := J) f k).trans (congrArg (sectionOfArrow (J := J)) hkf))) a p


theorem fiberRestriction_act_of_eq {V U W : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V))
    {f : U ⟶ V} (k : W ⟶ U) {kf : W ⟶ V} (hkf : k ≫ f = kf)
    {m n : G.Section (op U)} {m' n' : G.Section (op W)}
    (hm : G.objects.obj.map k.op m.val = m'.val)
    (hn : G.objects.obj.map k.op n.val = n'.val)
    (a : m ⟶ n) (a' : m' ⟶ n')
    (ha : sectionEquiv a'.map = G.arrows.obj.map k.op (sectionEquiv a.map))
    (p : fiber P f n) :
    fiberRestriction P k hkf m m' hm
      (P.act (((sectionParameter J).obj V).obj.elementsMk (op U) (sectionOfArrow f)) a p) =
    P.act (((sectionParameter J).obj V).obj.elementsMk (op W) (sectionOfArrow kf)) a'
      (fiberRestriction P k hkf n n' hn p) := by
  cases m' with | mk mv =>
    cases n' with | mk nv =>
      dsimp at hm hn
      subst mv nv
      have ha' : a' = (G.sectionRestriction k.op).map a := by
        apply (G.sectionArrowEquiv _ _).injective
        apply Subtype.ext
        change sectionEquiv a'.map = sectionEquiv (a.restrict G k.op).map
        rw [Operations.SectionArrow.restrict_map, sectionEquiv_naturality]
        exact ha
      subst a'
      exact fiberRestriction_act P k hkf a p

variable {U : C} {R : Sieve U}

/-- Change only the sheaf coordinate of the covering-sieve parameter. -/
def parameterCoordinate {A B : Sheaf J (Type (max u v))} (η : A ⟶ B) :
    parameter R A ⟶ parameter R B where
  app V := TypeCat.ofHom fun x => (x.1, η.hom.app V x.2)
  naturality V W k := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((⟨k.unop ≫ x.1.val, _⟩ : {f : W.unop ⟶ U // R f}), η.hom.app W (A.obj.map k x.2)) =
      ((⟨k.unop ≫ x.1.val, _⟩ : {f : W.unop ⟶ U // R f}), B.obj.map k (η.hom.app V x.2))
    apply Prod.ext
    · rfl
    · exact NatTrans.naturality_apply η.hom k x.2

def localArrow (x : (parameter R G.arrows).Elements) :
    (⟨G.source.hom.app x.obj x.val.2⟩ : G.Section x.obj) ⟶
      ⟨G.target.hom.app x.obj x.val.2⟩ :=
  (G.sectionArrowEquiv _ _).symm ⟨x.val.2, rfl, rfl⟩

def localAct (D : Data (G := G) R) (x : (parameter R G.arrows).Elements) :
    localValue D ((parameterCoordinate G.target).mapElements.obj x) →
      localValue D ((parameterCoordinate G.source).mapElements.obj x) :=
  (localBundle D ((parameterCoordinate G.target).mapElements.obj x)).act
    (((sectionParameter J).obj x.obj.unop).obj.elementsMk x.obj (sectionOfArrow (𝟙 _)))
    (localArrow x)


theorem localArrow_val (x : (parameter R G.arrows).Elements) :
    sectionEquiv (localArrow x).map = x.val.2 :=
  sectionEquiv.apply_symm_apply _

theorem localAct_natural (D : Data (G := G) R)
    {x y : (parameter R G.arrows).Elements} (k : x ⟶ y)
    (p : localValue D ((parameterCoordinate G.target).mapElements.obj x)) :
    localRestriction D ((parameterCoordinate G.source).mapElements.map k) (localAct D x p) =
      localAct D y (localRestriction D ((parameterCoordinate G.target).mapElements.map k) p) := by
  let ks := (parameterCoordinate (R := R) G.source).mapElements.map k
  let kt := (parameterCoordinate (R := R) G.target).mapElements.map k
  have ha : sectionEquiv (localArrow y).map =
      G.arrows.obj.map k.hom (sectionEquiv (localArrow x).map) := by
    rw [localArrow_val, localArrow_val]
    exact (congrArg (fun a : (parameter R G.arrows).obj y.obj => a.2) k.map_val).symm
  have hact := fiberRestriction_act_of_eq
    (localBundle D ((parameterCoordinate G.target).mapElements.obj x))
    k.hom.unop (Category.comp_id _)
    (congrArg Prod.snd ks.map_val) (congrArg Prod.snd kt.map_val)
    (localArrow x) (localArrow y) ha p
  dsimp only [localAct, localRestriction]
  change evaluate (localTransition D ks) _ _ = _
  erw [hact]
  exact evaluate_equivariant (localTransition D ks) (localArrow y) _

/-- The local action is a natural map of the anchored families. -/
def localAction (D : Data (G := G) R) :
    (parameterCoordinate G.target).mapElements ⋙ localFamily D ⟶
      (parameterCoordinate G.source).mapElements ⋙ localFamily D where
  app x := TypeCat.ofHom (localAct D x)
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (localAct_natural D k p).symm


/-- The corresponding change of coordinate after sheafification of the parameter. -/
def baseCoordinate {A B : Sheaf J (Type (max u v))} (η : A ⟶ B) :
    SheafRelation.product ((sectionParameter J).obj U) A ⟶
      SheafRelation.product ((sectionParameter J).obj U) B :=
  SheafRelation.lift (SheafRelation.fst _ _) (SheafRelation.snd _ _ ≫ η)

def coordinateSheaf (hR : R ∈ J U) (D : Data (G := G) R)
    {A : Sheaf J (Type (max u v))} (η : A ⟶ G.objects) :
    SheafSlice.ElementSheaves (SheafRelation.product ((sectionParameter J).obj U) A) :=
  SplitSheaf.elementSheaf (SplitSheaf.tySub (descendedFamily hR D) (baseCoordinate η))

/-- Pulling the extended family to a coordinate recovers its given local values. -/
def coordinateRecovery (hR : R ∈ J U) (D : Data (G := G) R)
    {A : Sheaf J (Type (max u v))} (η : A ⟶ G.objects) :
    ElementSheaf.presheaf _ ((parameterCoordinate η).mapElements ⋙ localFamily D) ≅
      ((parameterSheafEquivalence R A hR).inverse.obj (coordinateSheaf hR D η)).obj :=
  NatIso.ofComponents (fun x =>
    (recoveryAt hR D ((parameterCoordinate η).mapElements.obj x.unop.unop)).toIso)
    (by
      intro x y k
      apply ConcreteCategory.hom_ext
      intro p
      exact recoveryAt_natural hR D ((parameterCoordinate η).mapElements.map k.unop.unop) p)

/-- Extend the actual local action using full faithfulness on the arrow-coordinate site. -/
def descendedActionMap (hR : R ∈ J U) (D : Data (G := G) R) :
    coordinateSheaf hR D G.target ⟶ coordinateSheaf hR D G.source :=
  (parameterSheafEquivalence R G.arrows hR).inverse.preimage
    ⟨(coordinateRecovery hR D G.target).inv ≫
      Functor.whiskerLeft (opOpEquivalence (parameter R G.arrows).Elements).functor
        (localAction D) ≫ (coordinateRecovery hR D G.source).hom⟩


/-- The extended map computes the original action on every presented fiber. -/
theorem descendedActionMap_local (hR : R ∈ J U) (D : Data (G := G) R)
    (x : (parameter R G.arrows).Elements)
    (p : localValue D ((parameterCoordinate G.target).mapElements.obj x)) :
    (descendedActionMap hR D).hom.app
      (op (op ((parameterMap R G.arrows).mapElements.obj x)))
      (recoveryAt hR D ((parameterCoordinate G.target).mapElements.obj x) p) =
    recoveryAt hR D ((parameterCoordinate G.source).mapElements.obj x) (localAct D x p) := by
  have h := (parameterSheafEquivalence R G.arrows hR).inverse.map_preimage
    (show (parameterSheafEquivalence R G.arrows hR).inverse.obj (coordinateSheaf hR D G.target) ⟶
      (parameterSheafEquivalence R G.arrows hR).inverse.obj (coordinateSheaf hR D G.source) from
      ⟨(coordinateRecovery hR D G.target).inv ≫
        Functor.whiskerLeft (opOpEquivalence (parameter R G.arrows).Elements).functor
          (localAction D) ≫ (coordinateRecovery hR D G.source).hom⟩)
  have hh := congrArg (fun k => k.hom.app (op (op x))
    (recoveryAt hR D ((parameterCoordinate G.target).mapElements.obj x) p)) h
  change _ = recoveryAt hR D ((parameterCoordinate G.source).mapElements.obj x)
    (localAct D x ((recoveryAt hR D ((parameterCoordinate G.target).mapElements.obj x)).symm
      (recoveryAt hR D ((parameterCoordinate G.target).mapElements.obj x) p))) at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh


def actionPoint (x : ((sectionParameter J).obj U).obj.Elements)
    {m n : G.Section x.obj} (a : m ⟶ n) :
    (SheafRelation.product ((sectionParameter J).obj U) G.arrows).obj.Elements :=
  (SheafRelation.product ((sectionParameter J).obj U) G.arrows).obj.elementsMk x.obj (x.val, sectionEquiv a.map)

def sourceCast (x : ((sectionParameter J).obj U).obj.Elements)
    {m n : G.Section x.obj} (a : m ⟶ n) :
    (baseCoordinate G.source).hom.mapElements.obj (actionPoint x a) ⟶ Bundle.point G _ x m :=
  ElementFamilies.vertical _ (show
    (x.val, G.source.hom.app x.obj (sectionEquiv a.map)) = (x.val, m.val) from
      Prod.ext rfl (G.sectionArrowEquiv _ _ a).property.1)

def targetCast (x : ((sectionParameter J).obj U).obj.Elements)
    {m n : G.Section x.obj} (a : m ⟶ n) :
    Bundle.point G _ x n ⟶ (baseCoordinate G.target).hom.mapElements.obj (actionPoint x a) :=
  ElementFamilies.vertical _ (show
    (x.val, n.val) = (x.val, G.target.hom.app x.obj (sectionEquiv a.map)) from
      Prod.ext rfl (G.sectionArrowEquiv _ _ a).property.2.symm)

/-- The extended action on arbitrary sections, with the actual source and target retained. -/
def descendedAct (hR : R ∈ J U) (D : Data (G := G) R)
    (x : ((sectionParameter J).obj U).obj.Elements) {m n : G.Section x.obj}
    (a : m ⟶ n) (p : Bundle.Fiber G _ (descendedFamily hR D) x n) :
    Bundle.Fiber G _ (descendedFamily hR D) x m :=
  (descendedFamily hR D).family.map (sourceCast x a)
    ((descendedActionMap hR D).hom.app (op (op (actionPoint x a)))
      ((descendedFamily hR D).family.map (targetCast x a) p))

def actionPointMap {x y : ((sectionParameter J).obj U).obj.Elements} (f : x ⟶ y)
    {m n : G.Section x.obj} (a : m ⟶ n) :
    actionPoint x a ⟶ actionPoint y ((G.sectionRestriction f.hom).map a) :=
  Functor.Elements.homMk f.hom (by
    apply Prod.ext f.map_val
    change G.arrows.obj.map f.hom (sectionEquiv a.map) = sectionEquiv (a.restrict G f.hom).map
    rw [Operations.SectionArrow.restrict_map, sectionEquiv_naturality])

theorem familyActionMap_natural
    (F : (Bundle.base G ((sectionParameter J).obj U)).obj.Elements ⥤ Type (max u v))
    (M : (baseCoordinate G.target).hom.mapElements ⋙ F ⟶
      (baseCoordinate G.source).hom.mapElements ⋙ F)
    {x y : ((sectionParameter J).obj U).obj.Elements} (f : x ⟶ y)
    {m n : G.Section x.obj} (a : m ⟶ n) (p : F.obj (Bundle.point G _ x n)) :
    F.map (Bundle.pointArrow G _ f m)
      (F.map (sourceCast x a) (M.app (actionPoint x a) (F.map (targetCast x a) p))) =
    F.map (sourceCast y ((G.sectionRestriction f.hom).map a))
      (M.app (actionPoint y ((G.sectionRestriction f.hom).map a))
        (F.map (targetCast y ((G.sectionRestriction f.hom).map a))
          (F.map (Bundle.pointArrow G _ f n) p))) := by
  let b := (G.sectionRestriction f.hom).map a
  let k := actionPointMap f a
  have hs : sourceCast x a ≫ Bundle.pointArrow G _ f m =
      (baseCoordinate G.source).hom.mapElements.map k ≫ sourceCast y b := by
    apply Functor.Elements.hom_ext
    change (𝟙 x.obj) ≫ f.hom = f.hom ≫ 𝟙 y.obj
    simp only [Category.id_comp, Category.comp_id]
  have ht : targetCast x a ≫ (baseCoordinate G.target).hom.mapElements.map k =
      Bundle.pointArrow G _ f n ≫ targetCast y b := by
    apply Functor.Elements.hom_ext
    change (𝟙 x.obj) ≫ f.hom = f.hom ≫ 𝟙 y.obj
    simp only [Category.id_comp, Category.comp_id]
  change F.map _ (F.map _ (M.app _ (F.map _ p))) =
    F.map _ (M.app _ (F.map _ (F.map _ p)))
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, hs, F.map_comp, ConcreteCategory.comp_apply]
  have hn := NatTrans.naturality_apply M k
    (F.map (targetCast x a) p)
  change M.app _
    (F.map ((baseCoordinate G.target).hom.mapElements.map k) (F.map (targetCast x a) p)) =
      F.map ((baseCoordinate G.source).hom.mapElements.map k)
        (M.app _ (F.map (targetCast x a) p)) at hn
  rw [← hn]
  congr 2
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ht, F.map_comp]
  rfl


theorem descendedAct_natural (hR : R ∈ J U) (D : Data (G := G) R)
    {x y : ((sectionParameter J).obj U).obj.Elements} (f : x ⟶ y)
    {m n : G.Section x.obj} (a : m ⟶ n)
    (p : Bundle.Fiber G _ (descendedFamily hR D) x n) :
    (descendedFamily hR D).family.map (Bundle.pointArrow G _ f m) (descendedAct hR D x a p) =
      descendedAct hR D y ((G.sectionRestriction f.hom).map a)
        ((descendedFamily hR D).family.map (Bundle.pointArrow G _ f n) p) :=
  familyActionMap_natural (descendedFamily hR D).family
    (Functor.whiskerLeft
      (opOpEquivalence (SheafRelation.product ((sectionParameter J).obj U) G.arrows).obj.Elements).inverse
      (descendedActionMap hR D).hom) f a p


def presentedPoint (x : (parameter R G.arrows).Elements) :
    ((sectionParameter J).obj U).obj.Elements :=
  ((sectionParameter J).obj U).obj.elementsMk x.obj
    ((parameterMap R G.arrows).app x.obj x.val).1

theorem familyActionMap_presented
    (F : (Bundle.base G ((sectionParameter J).obj U)).obj.Elements ⥤ Type (max u v))
    (M : (baseCoordinate G.target).hom.mapElements ⋙ F ⟶
      (baseCoordinate G.source).hom.mapElements ⋙ F)
    (x : (parameter R G.arrows).Elements)
    (p : F.obj ((parameterMap R G.objects).mapElements.obj
      ((parameterCoordinate G.target).mapElements.obj x))) :
    F.map (sourceCast (presentedPoint x) (localArrow x))
      (M.app (actionPoint (presentedPoint x) (localArrow x))
        (F.map (targetCast (presentedPoint x) (localArrow x)) p)) =
    M.app ((parameterMap R G.arrows).mapElements.obj x) p := by
  let k : actionPoint (presentedPoint x) (localArrow x) ⟶
      (parameterMap R G.arrows).mapElements.obj x :=
    ElementFamilies.vertical _ (Prod.ext rfl (localArrow_val x))
  have hs : sourceCast (presentedPoint x) (localArrow x) =
      (baseCoordinate G.source).hom.mapElements.map k := by
    apply Functor.Elements.hom_ext
    rfl
  have ht : targetCast (presentedPoint x) (localArrow x) ≫
      (baseCoordinate G.target).hom.mapElements.map k = 𝟙 _ := by
    apply Functor.Elements.hom_ext
    change (𝟙 x.obj) ≫ 𝟙 x.obj = 𝟙 x.obj
    exact Category.id_comp _
  rw [hs]
  have hn := NatTrans.naturality_apply M k
    (F.map (targetCast (presentedPoint x) (localArrow x)) p)
  change M.app _ (F.map ((baseCoordinate G.target).hom.mapElements.map k)
      (F.map (targetCast (presentedPoint x) (localArrow x)) p)) = _ at hn
  erw [← hn]
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ht, F.map_id]
  rfl

theorem descendedAct_local (hR : R ∈ J U) (D : Data (G := G) R)
    (x : (parameter R G.arrows).Elements)
    (p : localValue D ((parameterCoordinate G.target).mapElements.obj x)) :
    descendedAct hR D (presentedPoint x) (localArrow x)
      (recoveryAt hR D ((parameterCoordinate G.target).mapElements.obj x) p) =
    recoveryAt hR D ((parameterCoordinate G.source).mapElements.obj x) (localAct D x p) :=
  (familyActionMap_presented (descendedFamily hR D).family
    (Functor.whiskerLeft
      (opOpEquivalence (SheafRelation.product ((sectionParameter J).obj U) G.arrows).obj.Elements).inverse
      (descendedActionMap hR D).hom) x _).trans (descendedActionMap_local hR D x p)


def parameterPoint {V : C} (f : V ⟶ U) (hf : R f) (m : G.Section (op V)) :
    (parameter R G.objects).Elements :=
  (parameter R G.objects).elementsMk (op V) (⟨f, hf⟩, m.val)

def basePoint {V : C} (f : V ⟶ U) : ((sectionParameter J).obj U).obj.Elements :=
  ((sectionParameter J).obj U).obj.elementsMk (op V)
    ((toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨f⟩)

theorem descendedAct_local_general (hR : R ∈ J U) (D : Data (G := G) R)
    {V : C} (f : V ⟶ U) (hf : R f) {m n : G.Section (op V)} (a : m ⟶ n)
    (p : localValue D (parameterPoint f hf n)) :
    descendedAct hR D (basePoint f) a (recoveryAt hR D (parameterPoint f hf n) p) =
      recoveryAt hR D (parameterPoint f hf m)
        ((localBundle D (parameterPoint f hf n)).act
          (((sectionParameter J).obj V).obj.elementsMk (op V) (sectionOfArrow (𝟙 V))) a p) := by
  have hs := (G.sectionArrowEquiv m n a).property.1
  have ht := (G.sectionArrowEquiv m n a).property.2
  change G.source.hom.app (op V) (sectionEquiv a.map) = m.val at hs
  change G.target.hom.app (op V) (sectionEquiv a.map) = n.val at ht
  generalize hv : sectionEquiv a.map = av at hs ht
  cases m with | mk mv =>
    cases n with | mk nv =>
      dsimp at hs ht
      subst mv nv
      let x := (parameter R G.arrows).elementsMk (op V) (⟨f, hf⟩, av)
      have he : a = localArrow x := by
        apply (G.sectionArrowEquiv _ _).injective
        apply Subtype.ext
        change sectionEquiv a.map = sectionEquiv (localArrow x).map
        rw [localArrow_val]
        exact hv
      subst a
      exact descendedAct_local hR D x p


theorem descendedAct_id_local (hR : R ∈ J U) (D : Data (G := G) R)
    {V : C} (f : V ⟶ U) (hf : R f) (m : G.Section (op V))
    (p : Bundle.Fiber G _ (descendedFamily hR D) (basePoint f) m) :
    descendedAct hR D (basePoint f) (𝟙 m) p = p := by
  obtain ⟨q, rfl⟩ := (recoveryAt hR D (parameterPoint f hf m)).surjective p
  rw [descendedAct_local_general hR D f hf]
  exact congrArg (recoveryAt hR D (parameterPoint f hf m))
    ((localBundle D (parameterPoint f hf m)).act_id
      (((sectionParameter J).obj V).obj.elementsMk (op V) (sectionOfArrow (𝟙 V))) m q)

theorem descendedAct_comp_local (hR : R ∈ J U) (D : Data (G := G) R)
    {V : C} (f : V ⟶ U) (hf : R f) {m n q : G.Section (op V)}
    (a : m ⟶ n) (b : n ⟶ q)
    (p : Bundle.Fiber G _ (descendedFamily hR D) (basePoint f) q) :
    descendedAct hR D (basePoint f) (a ≫ b) p =
      descendedAct hR D (basePoint f) a (descendedAct hR D (basePoint f) b p) := by
  obtain ⟨t, rfl⟩ := (recoveryAt hR D (parameterPoint f hf q)).surjective p
  rw [descendedAct_local_general hR D f hf,
    descendedAct_local_general hR D f hf, descendedAct_local_general hR D f hf]
  rw [(localBundle D (parameterPoint f hf q)).act_comp]
  rfl


theorem descendedAct_id (hR : R ∈ J U) (D : Data (G := G) R)
    (x : ((sectionParameter J).obj U).obj.Elements) (m : G.Section x.obj)
    (p : Bundle.Fiber G _ (descendedFamily hR D) x m) :
    descendedAct hR D x (𝟙 m) p = p := by
  let := parameterMap_isLocallySurjective R G.objects hR
  let S := Presheaf.imageSieve (parameterMap R G.objects) (x.val, m.val)
  apply SplitSheafDescent.fiber_ext (descendedFamily hR D) (Bundle.point G _ x m) S
    (Presheaf.imageSieve_mem J (parameterMap R G.objects)
      (show (Bundle.base G ((sectionParameter J).obj U)).obj.obj x.obj from (x.val, m.val)))
  intro V g hg
  obtain ⟨y, hy⟩ := hg
  let xg := ((sectionParameter J).obj U).obj.elementsMk (op V)
    (((sectionParameter J).obj U).obj.map g.op x.val)
  let k : x ⟶ xg := Functor.Elements.homMk g.op rfl
  change (descendedFamily hR D).family.map (Bundle.pointArrow G _ k m)
    (descendedAct hR D x (𝟙 m) p) = _
  rw [descendedAct_natural, (G.sectionRestriction g.op).map_id]
  have he : (toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨y.1.val⟩ =
      ((sectionParameter J).obj U).obj.map g.op x.val := congrArg Prod.fst hy
  have hl := descendedAct_id_local hR D y.1.val y.1.property (m.restrict G g.op)
  dsimp only [basePoint] at hl
  rw [he] at hl
  exact hl _


theorem descendedAct_comp (hR : R ∈ J U) (D : Data (G := G) R)
    (x : ((sectionParameter J).obj U).obj.Elements) {m n q : G.Section x.obj}
    (a : m ⟶ n) (b : n ⟶ q)
    (p : Bundle.Fiber G _ (descendedFamily hR D) x q) :
    descendedAct hR D x (a ≫ b) p = descendedAct hR D x a (descendedAct hR D x b p) := by
  let := parameterMap_isLocallySurjective R G.objects hR
  let S := Presheaf.imageSieve (parameterMap R G.objects) (x.val, m.val)
  apply SplitSheafDescent.fiber_ext (descendedFamily hR D) (Bundle.point G _ x m) S
    (Presheaf.imageSieve_mem J (parameterMap R G.objects)
      (show (Bundle.base G ((sectionParameter J).obj U)).obj.obj x.obj from (x.val, m.val)))
  intro V g hg
  obtain ⟨y, hy⟩ := hg
  let xg := ((sectionParameter J).obj U).obj.elementsMk (op V)
    (((sectionParameter J).obj U).obj.map g.op x.val)
  let k : x ⟶ xg := Functor.Elements.homMk g.op rfl
  change (descendedFamily hR D).family.map (Bundle.pointArrow G _ k m)
    (descendedAct hR D x (a ≫ b) p) =
    (descendedFamily hR D).family.map (Bundle.pointArrow G _ k m)
      (descendedAct hR D x a (descendedAct hR D x b p))
  rw [descendedAct_natural, descendedAct_natural, descendedAct_natural,
    (G.sectionRestriction g.op).map_comp]
  have he : (toSheafify J (uliftYoneda.{u}.obj U)).app (op V) ⟨y.1.val⟩ =
      ((sectionParameter J).obj U).obj.map g.op x.val := congrArg Prod.fst hy
  have hl := descendedAct_comp_local hR D y.1.val y.1.property
    ((G.sectionRestriction g.op).map a) ((G.sectionRestriction g.op).map b)
  dsimp only [basePoint] at hl
  rw [he] at hl
  exact hl _

/-- The descended family carries the original action, with its laws derived locally. -/
def descendedAction (hR : R ∈ J U) (D : Data (G := G) R) :
    Bundle.Action G ((sectionParameter J).obj U) where
  family := descendedFamily hR D
  act := descendedAct hR D
  act_id := descendedAct_id hR D
  act_comp := descendedAct_comp hR D
  natural := descendedAct_natural hR D

end SquareKit.SheafGroupoid.OriginalSite.Descent

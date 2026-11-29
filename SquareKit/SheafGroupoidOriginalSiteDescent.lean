import SquareKit.SheafGroupoidOriginalSite

/-! Fiber restriction for original-site descent of principal bundles. -/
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

theorem eqToHom_reindex_app {X Y : Sheaf J (Type (max u v))}
    (P : Bundle.Principal G X) {f g : Y ⟶ X} (h : f = g)
    (x : Y.obj.Elements) (m : G.Section x.obj) :
    (eqToHom (congrArg (Bundle.reindex P) h)).hom.app (Bundle.point G Y x m) =
      P.family.family.map (ElementFamilies.vertical _
        (Prod.ext (congrArg (fun k : Y ⟶ X => k.hom.app x.obj x.val) h)
          (rfl : m.val = m.val))) := by
  subst g
  simp only [eqToHom_refl, ElementFamilies.vertical_rfl]
  change 𝟙 _ = P.family.family.map (𝟙 _)
  rw [P.family.family.map_id]

theorem compositionIso_hom_app {V U W : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V))
    (f : U ⟶ V) (k : W ⟶ U) (x : ((sectionParameter J).obj W).obj.Elements)
    (m : G.Section x.obj) :
    (compositionIso P f k).hom.hom.app (Bundle.point G ((sectionParameter J).obj W) x m) =
      P.family.family.map (ElementFamilies.vertical _
        (Prod.ext (congrArg (fun a => a.hom.app x.obj x.val)
          ((sectionParameter J).map_comp k f)) (rfl : m.val = m.val))) :=
  eqToHom_reindex_app P ((sectionParameter J).map_comp k f) x m

theorem compositionIso_inv_app {V U W : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V))
    (f : U ⟶ V) (k : W ⟶ U) (x : ((sectionParameter J).obj W).obj.Elements)
    (m : G.Section x.obj) :
    (compositionIso P f k).inv.hom.app (Bundle.point G ((sectionParameter J).obj W) x m) =
      P.family.family.map (ElementFamilies.vertical _
        (Prod.ext (congrArg (fun a => a.hom.app x.obj x.val)
          ((sectionParameter J).map_comp k f).symm) (rfl : m.val = m.val))) :=
  eqToHom_reindex_app P ((sectionParameter J).map_comp k f).symm x m

/-- Restriction of a fiber retains its specified anchor and original-site arrow. -/
def fiberRestriction {V U W : C} (P : Bundle.Principal G ((sectionParameter J).obj V))
    {f : U ⟶ V} (k : W ⟶ U) {kf : W ⟶ V} (hkf : k ≫ f = kf)
    (m : G.Section (op U)) (n : G.Section (op W))
    (hm : G.objects.obj.map k.op m.val = n.val) : fiber P f m ⟶ fiber P kf n :=
  P.family.family.map (Functor.Elements.homMk k.op
    (Prod.ext ((restrict_sectionOfArrow (J := J) f k).trans
      (congrArg (sectionOfArrow (J := J)) hkf)) hm))

theorem evaluate_natural {V W U T : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)} {f : U ⟶ V} {g : U ⟶ W}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g)) (k : T ⟶ U)
    (kf : T ⟶ V) (kg : T ⟶ W) (hkf : k ≫ f = kf) (hkg : k ≫ g = kg)
    (m : G.Section (op U)) (n : G.Section (op T))
    (hm : G.objects.obj.map k.op m.val = n.val) (p : fiber P f m) :
    fiberRestriction Q k hkg m n hm (evaluate h m p) =
      evaluate (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := pseudofunctor G) h k kf kg hkf hkg) n
        (fiberRestriction P k hkf m n hm p) := by
  subst kf kg
  rw [pullHom_eq]
  let yt := ((sectionParameter J).obj T).obj.elementsMk (op T)
    (sectionOfArrow (J := J) (𝟙 T))
  let yu := ((sectionParameter J).obj U).obj.elementsMk (op U)
    (sectionOfArrow (J := J) (𝟙 U))
  let xt := Bundle.point G ((sectionParameter J).obj T) yt n
  let xp := Bundle.point G ((sectionParameter J).obj U) yu m
  let t : xp ⟶ (Bundle.baseMap ((sectionParameter J).map k)).hom.mapElements.obj xt :=
    Functor.Elements.homMk k.op (Prod.ext (by
      change ((sectionParameter J).obj U).obj.map k.op (sectionOfArrow (J := J) (𝟙 U)) =
        ((sectionParameter J).map k).hom.app (op T) (sectionOfArrow (J := J) (𝟙 T))
      rw [restrict_sectionOfArrow, map_generic, Category.comp_id]) hm)
  have hp : P.family.family.map (ElementFamilies.vertical _ (genericPairEq f m).symm) ≫
      (Bundle.reindex P ((sectionParameter J).map f)).family.family.map t =
      fiberRestriction P k rfl m n hm ≫
        P.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) n).symm) ≫
          (compositionIso P f k).hom.hom.app xt := by
    rw [compositionIso_hom_app]
    change P.family.family.map _ ≫ P.family.family.map _ =
      P.family.family.map _ ≫ P.family.family.map _ ≫ P.family.family.map _
    simp only [← P.family.family.map_comp]
    congr 1
    apply Functor.Elements.hom_ext
    simp [t, ElementFamilies.vertical]
    change k.op = k.op ≫ 𝟙 (op T) ≫ 𝟙 (op T)
    simp
  have hq : Q.family.family.map (ElementFamilies.vertical _ (genericPairEq g m)) ≫
      fiberRestriction Q k rfl m n hm =
      (Bundle.reindex Q ((sectionParameter J).map g)).family.family.map t ≫
        (compositionIso Q g k).inv.hom.app xt ≫
          Q.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ g) n)) := by
    rw [compositionIso_inv_app]
    change Q.family.family.map _ ≫ Q.family.family.map _ =
      Q.family.family.map _ ≫ Q.family.family.map _ ≫ Q.family.family.map _
    simp only [← Q.family.family.map_comp]
    congr 1
    apply Functor.Elements.hom_ext
    simp [t, ElementFamilies.vertical]
    change k.op = k.op ≫ 𝟙 (op T) ≫ 𝟙 (op T)
    simp
  change (Q.family.family.map (ElementFamilies.vertical _ (genericPairEq g m)) ≫
      fiberRestriction Q k rfl m n hm)
    (h.hom.app xp (P.family.family.map (ElementFamilies.vertical _ (genericPairEq f m).symm) p)) = _
  rw [hq]
  change ((compositionIso Q g k).inv.hom.app xt ≫ Q.family.family.map _)
    ((Bundle.reindex Q ((sectionParameter J).map g)).family.family.map t
      (h.hom.app xp (P.family.family.map _ p))) = _
  rw [← NatTrans.naturality_apply]
  change ((compositionIso Q g k).inv.hom.app xt ≫ Q.family.family.map _)
    (h.hom.app _ ((P.family.family.map _ ≫
      (Bundle.reindex P ((sectionParameter J).map f)).family.family.map t) p)) = _
  rw [hp]
  rfl

theorem fiberRestriction_id {V U : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V)) (f : U ⟶ V)
    (m : G.Section (op U)) :
    fiberRestriction P (𝟙 U) (Category.id_comp f) m m (G.objects.obj.map_id_apply _ _) =
      𝟙 (fiber P f m) := by
  unfold fiberRestriction
  convert P.family.family.map_id _ using 1
  congr 1

theorem fiberRestriction_comp {V U W T : C}
    (P : Bundle.Principal G ((sectionParameter J).obj V))
    {f : U ⟶ V} (k : W ⟶ U) (l : T ⟶ W) {kf : W ⟶ V} {lkf : T ⟶ V}
    (hkf : k ≫ f = kf) (hlkf : l ≫ kf = lkf) (hc : (l ≫ k) ≫ f = lkf)
    (m : G.Section (op U)) (n : G.Section (op W)) (q : G.Section (op T))
    (hm : G.objects.obj.map k.op m.val = n.val)
    (hn : G.objects.obj.map l.op n.val = q.val)
    (hq : G.objects.obj.map (l ≫ k).op m.val = q.val) :
    fiberRestriction P k hkf m n hm ≫ fiberRestriction P l hlkf n q hn =
      fiberRestriction P (l ≫ k) hc m q hq := by
  unfold fiberRestriction
  rw [← P.family.family.map_comp]
  congr 1

variable {U : C} (R : Sieve U)

abbrev Data := (pseudofunctor G).DescentData (fun i : R.arrows.category => i.obj.hom)

def index {V : C} (f : V ⟶ U) (hf : R f) : R.arrows.category := ⟨Over.mk f, hf⟩

variable {R}

abbrev localBundle (D : Data (G := G) R) (x : (parameter R G.objects).Elements) :=
  D.obj (index R x.val.1.val x.val.1.property)

abbrev localValue (D : Data (G := G) R) (x : (parameter R G.objects).Elements) :=
  fiber (localBundle D x) (𝟙 x.obj.unop) ⟨x.val.2⟩

/-- A native descent transition compares the bundle at an arrow with that at a refinement. -/
def localTransition (D : Data (G := G) R) {x y : (parameter R G.objects).Elements}
    (k : x ⟶ y) :
    Bundle.reindex (localBundle D x) ((sectionParameter J).map k.hom.unop) ⟶
      Bundle.reindex (localBundle D y) ((sectionParameter J).map (𝟙 y.obj.unop)) :=
  D.hom y.val.1.val
    (i₁ := index R x.val.1.val x.val.1.property)
    (i₂ := index R y.val.1.val y.val.1.property) k.hom.unop (𝟙 _) (by
    exact congrArg (fun z => z.1.val) k.map_val) (Category.id_comp _)

/-- Fiber restriction followed by the actual descent isomorphism. -/
def localRestriction (D : Data (G := G) R) {x y : (parameter R G.objects).Elements}
    (k : x ⟶ y) : localValue D x ⟶ localValue D y := TypeCat.ofHom fun p =>
  evaluate (localTransition D k) ⟨y.val.2⟩
    (fiberRestriction (localBundle D x) k.hom.unop (Category.comp_id _)
      ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val) p)

theorem localRestriction_id (D : Data (G := G) R) (x : (parameter R G.objects).Elements) :
    localRestriction D (𝟙 x) = 𝟙 (localValue D x) := by
  apply ConcreteCategory.hom_ext
  intro p
  dsimp only [localRestriction, localTransition]
  erw [D.hom_self x.val.1.val (i := index R x.val.1.val x.val.1.property)
    (𝟙 x.obj.unop) (Category.id_comp _)]
  change evaluate (𝟙 (Bundle.reindex (localBundle D x)
    ((sectionParameter J).map (𝟙 x.obj.unop)))) ⟨x.val.2⟩ _ = p
  rw [evaluate_id]
  exact ConcreteCategory.congr_hom (fiberRestriction_id (localBundle D x) (𝟙 x.obj.unop) ⟨x.val.2⟩) p

theorem localTransition_comp (D : Data (G := G) R)
    {x y z : (parameter R G.objects).Elements} (k : x ⟶ y) (l : y ⟶ z) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
        (localTransition D k) l.hom.unop (k ≫ l).hom.unop l.hom.unop
        rfl (Category.comp_id _) ≫ localTransition D l = localTransition D (k ≫ l) := by
  unfold localTransition
  erw [D.pullHom_hom l.hom.unop y.val.1.val z.val.1.val
    (congrArg (fun a => a.1.val) l.map_val)
    (i₁ := index R x.val.1.val x.val.1.property)
    (i₂ := index R y.val.1.val y.val.1.property)
    k.hom.unop (𝟙 _) (congrArg (fun a => a.1.val) k.map_val) (Category.id_comp _)
    (k ≫ l).hom.unop l.hom.unop rfl (Category.comp_id _)]
  exact D.hom_comp z.val.1.val
    (i₁ := index R x.val.1.val x.val.1.property)
    (i₂ := index R y.val.1.val y.val.1.property)
    (i₃ := index R z.val.1.val z.val.1.property)
    (k ≫ l).hom.unop l.hom.unop (𝟙 _)
    (congrArg (fun a => a.1.val) (k ≫ l).map_val)
    (congrArg (fun a => a.1.val) l.map_val) (Category.id_comp _)

theorem localRestriction_comp (D : Data (G := G) R)
    {x y z : (parameter R G.objects).Elements} (k : x ⟶ y) (l : y ⟶ z) :
    localRestriction D k ≫ localRestriction D l = localRestriction D (k ≫ l) := by
  apply ConcreteCategory.hom_ext
  intro p
  change evaluate (localTransition D l) ⟨z.val.2⟩
    (fiberRestriction (localBundle D y) l.hom.unop (Category.comp_id _)
      ⟨y.val.2⟩ ⟨z.val.2⟩ (congrArg Prod.snd l.map_val)
      (evaluate (localTransition D k) ⟨y.val.2⟩
        (fiberRestriction (localBundle D x) k.hom.unop (Category.comp_id _)
          ⟨x.val.2⟩ ⟨y.val.2⟩ (congrArg Prod.snd k.map_val) p))) = _
  rw [evaluate_natural (localTransition D k) l.hom.unop
    (k ≫ l).hom.unop l.hom.unop rfl (Category.comp_id _)]
  rw [← evaluate_comp, localTransition_comp]
  congr 1
  exact ConcreteCategory.congr_hom (fiberRestriction_comp (localBundle D x)
    k.hom.unop l.hom.unop (Category.comp_id _) rfl (Category.comp_id _)
    ⟨x.val.2⟩ ⟨y.val.2⟩ ⟨z.val.2⟩ (congrArg Prod.snd k.map_val)
    (congrArg Prod.snd l.map_val) (congrArg Prod.snd (k ≫ l).map_val)) p

/-- The anchored presheaf is constructed from all native local objects and transitions. -/
def localFamily (D : Data (G := G) R) : (parameter R G.objects).Elements ⥤ Type (max u v) where
  obj := localValue D
  map := localRestriction D
  map_id := localRestriction_id D
  map_comp k l := (localRestriction_comp D k l).symm

def evaluateIso {V W T : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)} {f : T ⟶ V} {g : T ⟶ W}
    (e : Bundle.reindex P ((sectionParameter J).map f) ≅
      Bundle.reindex Q ((sectionParameter J).map g)) (m : G.Section (op T)) :
    fiber P f m ≃ fiber Q g m where
  toFun := evaluate e.hom m
  invFun := evaluate e.inv m
  left_inv p := by rw [← evaluate_comp, e.hom_inv_id, evaluate_id]
  right_inv p := by rw [← evaluate_comp, e.inv_hom_id, evaluate_id]

/-- A refinement compares the assembled fiber with the original local bundle fiber. -/
def comparisonAt (D : Data (G := G) R) {x y : (parameter R G.objects).Elements}
    (k : x ⟶ y) : fiber (localBundle D x) k.hom.unop ⟨y.val.2⟩ ≃ localValue D y :=
  evaluateIso (asIso (localTransition D k)) ⟨y.val.2⟩

theorem comparisonAt_natural (D : Data (G := G) R)
    {x y z : (parameter R G.objects).Elements} (k : x ⟶ y) (l : y ⟶ z)
    (p : fiber (localBundle D x) k.hom.unop ⟨y.val.2⟩) :
    localRestriction D l (comparisonAt D k p) =
      comparisonAt D (k ≫ l)
        (fiberRestriction (localBundle D x) l.hom.unop rfl
          ⟨y.val.2⟩ ⟨z.val.2⟩ (congrArg Prod.snd l.map_val) p) := by
  change evaluate (localTransition D l) ⟨z.val.2⟩
    (fiberRestriction (localBundle D y) l.hom.unop (Category.comp_id _)
      ⟨y.val.2⟩ ⟨z.val.2⟩ (congrArg Prod.snd l.map_val)
      (evaluate (localTransition D k) ⟨y.val.2⟩ p)) = _
  rw [evaluate_natural (localTransition D k) l.hom.unop
    (k ≫ l).hom.unop l.hom.unop rfl (Category.comp_id _)]
  rw [← evaluate_comp, localTransition_comp]
  rfl


/-- Read an assembled value in the total sheaf of a fixed local bundle. -/
def comparisonTotal (D : Data (G := G) R) {x y : (parameter R G.objects).Elements}
    (k : x ⟶ y) (p : localValue D y) :
    (SplitSheaf.extension (localBundle D x).family).obj.obj y.obj :=
  ⟨(sectionOfArrow k.hom.unop, y.val.2), (comparisonAt D k).symm p⟩

theorem comparisonTotal_natural (D : Data (G := G) R)
    {x y z : (parameter R G.objects).Elements} (k : x ⟶ y) (l : y ⟶ z)
    (p : localValue D y) :
    (SplitSheaf.extension (localBundle D x).family).obj.map l.hom (comparisonTotal D k p) =
      comparisonTotal D (k ≫ l) (localRestriction D l p) := by
  apply ElementFamilies.total_ext _ (show
    ((Bundle.base G ((sectionParameter J).obj x.obj.unop)).obj.map l.hom)
      (sectionOfArrow k.hom.unop, y.val.2) =
      (sectionOfArrow (k ≫ l).hom.unop, z.val.2) by
    apply Prod.ext
    · exact restrict_sectionOfArrow k.hom.unop l.hom.unop
    · exact congrArg (fun a : (parameter R G.objects).obj z.obj => a.2) l.map_val)
  change (localBundle D x).family.family.map _
    ((localBundle D x).family.family.map _ ((comparisonAt D k).symm p)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply (comparisonAt D (k ≫ l)).injective
  change comparisonAt D (k ≫ l) ((localBundle D x).family.family.map _
    ((comparisonAt D k).symm p)) =
    comparisonAt D (k ≫ l) ((comparisonAt D (k ≫ l)).symm (localRestriction D l p))
  rw [Equiv.apply_symm_apply]
  calc
    _ = comparisonAt D (k ≫ l) (fiberRestriction (localBundle D x) l.hom.unop rfl
        ⟨y.val.2⟩ ⟨z.val.2⟩ (congrArg Prod.snd l.map_val) ((comparisonAt D k).symm p)) := by
      congr 2
      change ConcreteCategory.hom ((localBundle D x).family.family.map _) =
        ConcreteCategory.hom ((localBundle D x).family.family.map _)
      congr 1
      apply Functor.congr_map
      apply Functor.Elements.hom_ext
      simp [ElementFamilies.vertical]
    _ = localRestriction D l (comparisonAt D k ((comparisonAt D k).symm p)) :=
      (comparisonAt_natural D k l _).symm
    _ = _ := by rw [Equiv.apply_symm_apply]


open ElementSite in
def localTotalFamily (D : Data (G := G) R)
    {X : Site (parameter R G.objects)} {S : Sieve X.unop.obj.unop}
    (s : Presieve.FamilyOfElements (ElementSheaf.presheaf _ (localFamily D))
      (up (parameter R G.objects) (X := X) S).arrows) :
    Presieve.FamilyOfElements (SplitSheaf.extension (localBundle D X.unop).family).obj S.arrows :=
  fun _V f hf => comparisonTotal D (arrow (parameter R G.objects) f X.unop.val).unop
    (s (arrow (parameter R G.objects) f X.unop.val) hf)

open ElementSite in
theorem localTotalFamily_at (D : Data (G := G) R)
    {X : Site (parameter R G.objects)} {S : Sieve X.unop.obj.unop}
    (s : Presieve.FamilyOfElements (ElementSheaf.presheaf _ (localFamily D))
      (up (parameter R G.objects) (X := X) S).arrows) (hs : s.Compatible)
    {Y : Site (parameter R G.objects)} (f : Y ⟶ X) (hf : up _ S f) :
    localTotalFamily D s ((projection _).map f) hf = comparisonTotal D f.unop (s f hf) := by
  let F := parameter R G.objects
  let g : Y ⟶ point F ((projection F).obj Y) (F.map f.unop.hom X.unop.val) :=
    (ElementFamilies.vertical F f.unop.map_val).op
  have hg : g ≫ arrow F ((projection F).map f) X.unop.val = f := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    simp [g, ElementFamilies.vertical]
  have hc : up F S (g ≫ arrow F ((projection F).map f) X.unop.val) := by
    rw [hg]
    exact hf
  have h := hs.to_sieveCompatible (arrow F ((projection F).map f) X.unop.val) g hf
  have he := congrArg (fun k : {k : Y ⟶ X // up F S k} => s k.val k.property)
    (show (⟨g ≫ arrow F ((projection F).map f) X.unop.val, hc⟩ : {k : Y ⟶ X // up F S k}) = ⟨f, hf⟩
      from Subtype.ext hg)
  have h' : s f hf = localRestriction D g.unop
      (s (arrow F ((projection F).map f) X.unop.val) hf) := he.symm.trans h
  rw [h']
  have hn := comparisonTotal_natural D
    (arrow F ((projection F).map f) X.unop.val).unop g.unop
    (s (arrow F ((projection F).map f) X.unop.val) hf)
  have hg' : (arrow F ((projection F).map f) X.unop.val).unop ≫ g.unop = f.unop :=
    congrArg Quiver.Hom.unop hg
  rw [hg'] at hn
  change _ = comparisonTotal D f.unop _
  erw [← hn]
  change _ = (SplitSheaf.extension (localBundle D X.unop).family).obj.map (𝟙 _) _
  rw [(SplitSheaf.extension (localBundle D X.unop).family).obj.map_id]
  rfl


open ElementSite in
theorem localTotalFamily_compatible (D : Data (G := G) R)
    {X : Site (parameter R G.objects)} {S : Sieve X.unop.obj.unop}
    (s : Presieve.FamilyOfElements (ElementSheaf.presheaf _ (localFamily D))
      (up (parameter R G.objects) (X := X) S).arrows) (hs : s.Compatible) :
    (localTotalFamily D s).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).2
  intro V W f g hf
  let F := parameter R G.objects
  let f' := arrow F f X.unop.val
  let g' := arrow F g (F.map f.op X.unop.val)
  have h := localTotalFamily_at D s hs (g' ≫ f') (S.downward_closed hf g)
  change localTotalFamily D s (g ≫ f) _ = _ at h
  rw [h, hs.to_sieveCompatible f' g' hf]
  exact (comparisonTotal_natural D f'.unop g'.unop (s f' hf)).symm


theorem comparisonTotal_injective (D : Data (G := G) R)
    {x y : (parameter R G.objects).Elements} (k : x ⟶ y) :
    Function.Injective (comparisonTotal D k) := by
  intro p q h
  apply (comparisonAt D k).symm.injective
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

open ElementSite in
theorem localFamily_isSheaf (D : Data (G := G) R) :
    Presieve.IsSheaf (topology (parameter R G.objects) J)
      (ElementSheaf.presheaf _ (localFamily D)) := by
  intro X S hS
  rw [← up_down (parameter R G.objects) S]
  intro s hs
  let B := (localBundle D X.unop).family
  have hB := (isSheaf_iff_isSheaf_of_type J _).1 B.isSheaf
  obtain ⟨t, ht, hut⟩ := hB (down _ S) hS (localTotalFamily D s)
    (localTotalFamily_compatible D s hs)
  have hp : t.1 = (sectionOfArrow (J := J) (𝟙 X.unop.obj.unop), X.unop.val.2) := by
    apply (((isSheaf_iff_isSheaf_of_type J _).1
      (Bundle.base G ((sectionParameter J).obj X.unop.obj.unop)).property)
        (down _ S) hS).isSeparatedFor.ext
    intro V f hf
    have h := congrArg Sigma.fst (ht f hf)
    change (Bundle.base G ((sectionParameter J).obj X.unop.obj.unop)).obj.map f.op t.1 =
      (sectionOfArrow f, G.objects.obj.map f.op X.unop.val.2) at h
    apply h.trans
    change (sectionOfArrow f, _) = (_, _)
    apply Prod.ext
    · simpa using (restrict_sectionOfArrow (J := J) (𝟙 X.unop.obj.unop) f).symm
    · rfl
  let p : localValue D X.unop := comparisonAt D (𝟙 X.unop)
    (B.family.map (ElementFamilies.vertical _ hp) t.2)
  have he : t = comparisonTotal D (𝟙 X.unop) p := by
    apply ElementFamilies.total_ext _ hp
    exact ((comparisonAt D (𝟙 X.unop)).symm_apply_apply _).symm
  refine ⟨p, ?_, ?_⟩
  · intro Y f hf
    apply comparisonTotal_injective D f.unop
    have h := (ht ((projection _).map f) hf).trans (localTotalFamily_at D s hs f hf)
    rw [he] at h
    have hn := comparisonTotal_natural D (𝟙 X.unop) f.unop p
    rw [Category.id_comp] at hn
    exact hn.symm.trans h
  · intro q hq
    apply comparisonTotal_injective D (𝟙 X.unop)
    rw [← he]
    apply hut
    intro V f hf
    have hn := comparisonTotal_natural D (𝟙 X.unop)
      (arrow (parameter R G.objects) f X.unop.val).unop q
    rw [Category.id_comp] at hn
    erw [hn]
    change comparisonTotal D _ ((localFamily D).map _ q) = _
    exact congrArg (comparisonTotal D (arrow (parameter R G.objects) f X.unop.val).unop)
      (hq (arrow (parameter R G.objects) f X.unop.val) hf)


/-- The sheaf of anchored fibers before extending from the covering sieve. -/
def localSheaf (D : Data (G := G) R) :
    Sheaf (ElementSite.topology (parameter R G.objects) J) (Type (max u v)) :=
  ⟨ElementSheaf.presheaf _ (localFamily D),
    (isSheaf_iff_isSheaf_of_type _ _).2 (localFamily_isSheaf D)⟩

/-- Extend the anchored family across the locally bijective parameter map. -/
def descendedSheaf (hR : R ∈ J U) (D : Data (G := G) R) :
    SheafSlice.ElementSheaves (Bundle.base G ((sectionParameter J).obj U)) :=
  (parameterSheafEquivalence R G.objects hR).functor.obj (localSheaf D)

/-- The resulting family retains the original section universe. -/
def descendedFamily (hR : R ∈ J U) (D : Data (G := G) R) :
    SplitSheaf.Ty (Bundle.base G ((sectionParameter J).obj U)) where
  family := ElementSheaf.family _ (descendedSheaf hR D).obj
  isSheaf := (SheafSlice.totalSheaf _ (descendedSheaf hR D)).property

/-- Restriction of the extended sheaf recovers the constructed local family. -/
def descendedSheafRecovery (hR : R ∈ J U) (D : Data (G := G) R) :
    localSheaf D ≅ (parameterSheafEquivalence R G.objects hR).inverse.obj
      (descendedSheaf hR D) :=
  (parameterSheafEquivalence R G.objects hR).unitIso.app (localSheaf D)


/-- The comparison acts on actual fibers, without replacing their values. -/
def recoveryAt (hR : R ∈ J U) (D : Data (G := G) R)
    (x : (parameter R G.objects).Elements) :
    localValue D x ≃ (descendedFamily hR D).family.obj
      ((parameterMap R G.objects).mapElements.obj x) :=
  (Iso.app (show (localSheaf D).obj ≅
    ((parameterSheafEquivalence R G.objects hR).inverse.obj (descendedSheaf hR D)).obj from
      ⟨(descendedSheafRecovery hR D).hom.hom, (descendedSheafRecovery hR D).inv.hom,
        congrArg (fun k => k.hom) (descendedSheafRecovery hR D).hom_inv_id,
        congrArg (fun k => k.hom) (descendedSheafRecovery hR D).inv_hom_id⟩) (op (op x))).toEquiv

theorem recoveryAt_natural (hR : R ∈ J U) (D : Data (G := G) R)
    {x y : (parameter R G.objects).Elements} (k : x ⟶ y) (p : localValue D x) :
    recoveryAt hR D y (localRestriction D k p) =
      (descendedFamily hR D).family.map ((parameterMap R G.objects).mapElements.map k)
        (recoveryAt hR D x p) :=
  (NatTrans.naturality_apply (descendedSheafRecovery hR D).hom.hom k.op.op p)

end SquareKit.SheafGroupoid.OriginalSite.Descent

import SquareKit.SheafGroupoidOriginalSiteRecovery

/-! Native restriction comparisons for the recovered descent object. -/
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

omit [G.Laws] in
theorem reindexFiberEq {U V W : C} (f : V ⟶ U) (k : W ⟶ V) (m : G.Section (op W)) :
    (((sectionParameter J).map f).hom.app (op W) (basePoint k).val, m.val) =
      (sectionOfArrow (k ≫ f), m.val) :=
  Prod.ext ((basePoint_map f k).trans (toSheafify_arrow (k ≫ f))) rfl

def reindexFiberEquiv {U V W : C} (P : Bundle.Principal G ((sectionParameter J).obj U))
    (f : V ⟶ U) (k : W ⟶ V) (m : G.Section (op W)) :
    Bundle.Fiber G _ (Bundle.reindex P ((sectionParameter J).map f)).family (basePoint k) m ≃
      fiber P (k ≫ f) m :=
  familyTransport _ P.family.family (reindexFiberEq f k m)

theorem evaluate_pullHom_basePoint {V W U T : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)} {f : U ⟶ V} {g : U ⟶ W}
    (h : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g)) (k : T ⟶ U) (m : G.Section (op T))
    (p : Bundle.Fiber G _ (Bundle.reindex P ((sectionParameter J).map f)).family (basePoint k) m) :
    evaluate (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      h k (k ≫ f) (k ≫ g)) m (reindexFiberEquiv P f k m p) =
      reindexFiberEquiv Q g k m (h.hom.app (Bundle.point G _ (basePoint k) m) p) := by
  let xt := ((sectionParameter J).obj T).obj.elementsMk (op T) (sectionOfArrow (J := J) (𝟙 T))
  let yt := ((sectionParameter J).obj U).obj.elementsMk (op T)
    (((sectionParameter J).map k).hom.app (op T) xt.val)
  let t : Bundle.point G ((sectionParameter J).obj U) (basePoint k) m ⟶
      Bundle.point G ((sectionParameter J).obj U) yt m :=
    ElementFamilies.vertical _ (show ((basePoint k).val, m.val) = (yt.val, m.val) from
      Prod.ext ((toSheafify_arrow k).trans (map_generic k).symm) rfl)
  have hp : P.family.family.map (ElementFamilies.vertical _ (reindexFiberEq f k m)) ≫
      P.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) m).symm) ≫
        (compositionIso P f k).hom.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m) =
      (Bundle.reindex P ((sectionParameter J).map f)).family.family.map t := by
    rw [compositionIso_hom_app]
    change P.family.family.map _ ≫ P.family.family.map _ ≫ P.family.family.map _ = P.family.family.map _
    rw [← P.family.family.map_comp, ← P.family.family.map_comp]
    apply Functor.congr_map
    apply Functor.Elements.hom_ext
    change (𝟙 (op T)) ≫ (𝟙 (op T)) ≫ 𝟙 (op T) = 𝟙 (op T)
    simp only [Category.id_comp]
  have hq : (Bundle.reindex Q ((sectionParameter J).map g)).family.family.map t ≫
      (compositionIso Q g k).inv.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m) ≫
        Q.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ g) m)) =
      Q.family.family.map (ElementFamilies.vertical _ (reindexFiberEq g k m)) := by
    rw [compositionIso_inv_app]
    change Q.family.family.map _ ≫ Q.family.family.map _ ≫ Q.family.family.map _ = Q.family.family.map _
    rw [← Q.family.family.map_comp, ← Q.family.family.map_comp]
    apply Functor.congr_map
    apply Functor.Elements.hom_ext
    change (𝟙 (op T)) ≫ (𝟙 (op T)) ≫ 𝟙 (op T) = 𝟙 (op T)
    simp only [Category.id_comp]
  rw [pullHom_eq]
  unfold evaluate
  change Q.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ g) m))
    ((compositionIso Q g k).inv.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m)
      (h.hom.app (Bundle.point G ((sectionParameter J).obj U) yt m)
        ((compositionIso P f k).hom.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m)
          (P.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) m).symm)
            (P.family.family.map (ElementFamilies.vertical _ (reindexFiberEq f k m)) p))))) =
    Q.family.family.map (ElementFamilies.vertical _ (reindexFiberEq g k m))
      (h.hom.app (Bundle.point G ((sectionParameter J).obj U) (basePoint k) m) p)
  have hp' := ConcreteCategory.congr_hom hp p
  change (compositionIso P f k).hom.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m)
    (P.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) m).symm)
      (P.family.family.map (ElementFamilies.vertical _ (reindexFiberEq f k m)) p)) = _ at hp' 
  rw [hp']
  erw [NatTrans.naturality_apply h.hom t]
  exact ConcreteCategory.congr_hom hq (h.hom.app (Bundle.point G _ (basePoint k) m) p)


theorem evaluate_ext {V W U : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj W)} {f : U ⟶ V} {g : U ⟶ W}
    (a b : Bundle.reindex P ((sectionParameter J).map f) ⟶
      Bundle.reindex Q ((sectionParameter J).map g))
    (h : ∀ {T : C} (k : T ⟶ U) (m : G.Section (op T)) (p : fiber P (k ≫ f) m),
      evaluate (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
        a k (k ≫ f) (k ≫ g)) m p =
      evaluate (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
        b k (k ≫ f) (k ≫ g)) m p) : a = b := by
  apply Bundle.Map.ext
  apply familyMap_ext_of_basePoints
  intro T k m p
  apply (reindexFiberEquiv Q g k m).injective
  have hh := h k m (reindexFiberEquiv P f k m p)
  rw [evaluate_pullHom_basePoint, evaluate_pullHom_basePoint] at hh
  exact hh


theorem evaluate_reindexed_basePoint {V U T : C}
    {P : Bundle.Principal G ((sectionParameter J).obj V)}
    {Q : Bundle.Principal G ((sectionParameter J).obj U)} (f : V ⟶ U)
    (h : P ⟶ Bundle.reindex Q ((sectionParameter J).map f)) (k : T ⟶ V)
    (m : G.Section (op T)) (p : Bundle.Fiber G _ P.family (basePoint k) m) :
    evaluate (h.reindex ((sectionParameter J).map k) ≫ (compositionIso Q f k).inv) m
      (parameterFiberEquiv P (parameterPoint k (show (⊤ : Sieve V) k from trivial) m) p) =
      reindexFiberEquiv Q f k m (h.hom.app (Bundle.point G _ (basePoint k) m) p) := by
  let xt := ((sectionParameter J).obj T).obj.elementsMk (op T) (sectionOfArrow (J := J) (𝟙 T))
  let yt := ((sectionParameter J).obj V).obj.elementsMk (op T)
    (((sectionParameter J).map k).hom.app (op T) xt.val)
  let t : Bundle.point G ((sectionParameter J).obj V) (basePoint k) m ⟶
      Bundle.point G ((sectionParameter J).obj V) yt m :=
    ElementFamilies.vertical _ (show ((basePoint k).val, m.val) = (yt.val, m.val) from
      Prod.ext ((toSheafify_arrow k).trans (map_generic k).symm) rfl)
  have hp : P.family.family.map (ElementFamilies.vertical _
      (show ((basePoint k).val, m.val) = (sectionOfArrow k, m.val) from
        Prod.ext (toSheafify_arrow k) rfl)) ≫
      P.family.family.map (ElementFamilies.vertical _ (genericPairEq k m).symm) =
      P.family.family.map t := by
    rw [← P.family.family.map_comp]
    apply Functor.congr_map
    apply Functor.Elements.hom_ext
    exact Category.id_comp _
  have hq : (Bundle.reindex Q ((sectionParameter J).map f)).family.family.map t ≫
      (compositionIso Q f k).inv.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m) ≫
        Q.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) m)) =
      Q.family.family.map (ElementFamilies.vertical _ (reindexFiberEq f k m)) := by
    rw [compositionIso_inv_app]
    change Q.family.family.map _ ≫ Q.family.family.map _ ≫ Q.family.family.map _ = Q.family.family.map _
    rw [← Q.family.family.map_comp, ← Q.family.family.map_comp]
    apply Functor.congr_map
    apply Functor.Elements.hom_ext
    change (𝟙 (op T)) ≫ (𝟙 (op T)) ≫ 𝟙 (op T) = 𝟙 (op T)
    simp only [Category.id_comp]
  unfold evaluate
  change Q.family.family.map (ElementFamilies.vertical _ (genericPairEq (k ≫ f) m))
    ((compositionIso Q f k).inv.hom.app (Bundle.point G ((sectionParameter J).obj T) xt m)
      (h.hom.app (Bundle.point G ((sectionParameter J).obj V) yt m)
        (P.family.family.map (ElementFamilies.vertical _ (genericPairEq k m).symm)
          (P.family.family.map (ElementFamilies.vertical _
            (show ((basePoint k).val, m.val) = (sectionOfArrow k, m.val) from
              Prod.ext (toSheafify_arrow k) rfl)) p)))) = _
  have hp' := ConcreteCategory.congr_hom hp p
  change P.family.family.map (ElementFamilies.vertical _ (genericPairEq k m).symm)
    (P.family.family.map (ElementFamilies.vertical _
      (show ((basePoint k).val, m.val) = (sectionOfArrow k, m.val) from
        Prod.ext (toSheafify_arrow k) rfl)) p) = _ at hp'
  rw [hp']
  erw [NatTrans.naturality_apply h.hom t]
  exact ConcreteCategory.congr_hom hq (h.hom.app (Bundle.point G _ (basePoint k) m) p)

def recoveryAlong {U V : C} {R : Sieve U} (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) {W : C} (k : W ⟶ V) :
    Bundle.reindex (D.obj (index R f hf)) ((sectionParameter J).map k) ⟶
      Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map (k ≫ f)) :=
  (recoveryMap hR D f hf).reindex ((sectionParameter J).map k) ≫
    (compositionIso (descendedPrincipal hR D) f k).inv

theorem recoveryAlong_value {U V : C} {R : Sieve U} (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) {W : C} (k : W ⟶ V) (m : G.Section (op W))
    (p : fiber (D.obj (index R f hf)) k m) :
    evaluate (recoveryAlong hR D f hf k) m p =
      parameterFiberEquiv (descendedPrincipal hR D)
        (parameterPoint (k ≫ f) (R.downward_closed hf k) m)
        (recoveryAt hR D (parameterPoint (k ≫ f) (R.downward_closed hf k) m)
          (refineValue D f hf k m p)) := by
  obtain ⟨p₀,rfl⟩ := (parameterFiberEquiv (D.obj (index R f hf))
    (parameterPoint k (show (⊤ : Sieve V) k from trivial) m)).surjective p
  unfold recoveryAlong
  rw [evaluate_reindexed_basePoint]
  have hr := recoveryFamilyIso_local hR D f hf
    (parameterPoint k (show (⊤ : Sieve V) k from trivial) m)
  change reindexFiberEquiv (descendedPrincipal hR D) f k m
    ((recoveryFamilyIso hR D f hf).hom.app _ p₀) = _
  erw [hr]
  erw [presentedRecoveryIso_value hR D f hf k m p₀]
  let q := recoveryAt hR D (parameterPoint (k ≫ f) (R.downward_closed hf k) m)
    (refineValue D f hf k m
      (parameterFiberEquiv (D.obj (index R f hf))
        (parameterPoint k (show (⊤ : Sieve V) k from trivial) m) p₀))
  change (descendedFamily hR D).family.map (ElementFamilies.vertical _ (reindexFiberEq f k m))
    ((descendedFamily hR D).family.map (ElementFamilies.vertical _
      (show ((basePoint (k ≫ f)).val, m.val) =
        (((sectionParameter J).map f).hom.app (op W) (basePoint k).val, m.val) from
          Prod.ext (basePoint_map f k).symm rfl)) q) =
    (descendedFamily hR D).family.map (ElementFamilies.vertical _
      (show ((basePoint (k ≫ f)).val, m.val) = (sectionOfArrow (k ≫ f), m.val) from
        Prod.ext (toSheafify_arrow (k ≫ f)) rfl)) q

  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2
  apply Functor.congr_map
  apply Functor.Elements.hom_ext
  exact Category.id_comp _


open CategoryTheory.Bicategory

universe a b

theorem pullHom_normalized {U V W : C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a,b}) {P : F.obj (.mk (op V))} {Q : F.obj (.mk (op U))}
    (f : V ⟶ U) (h : P ⟶ (F.map f.op.toLoc).toFunctor.obj Q)
    (k : W ⟶ V) (q : W ⟶ U) (hk : k ≫ f = q) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
      ((F.mapId (.mk (op V))).hom.toNatTrans.app P ≫ h) k k q (Category.comp_id _) hk =
    (F.map k.op.toLoc).toFunctor.map h ≫
      (F.mapComp' f.op.toLoc k.op.toLoc q.op.toLoc (by simp [← hk])).inv.toNatTrans.app Q := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [Functor.map_comp]
  erw [F.mapComp'_id_comp_hom_app k.op.toLoc P]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  have hc : (F.mapId (.mk (op V))).inv.toNatTrans.app P ≫
      (F.mapId (.mk (op V))).hom.toNatTrans.app P = 𝟙 P :=
    (Cat.Hom.toNatIso (F.mapId (.mk (op V)))).inv_hom_id_app P
  rw [hc]
  erw [(F.map k.op.toLoc).toFunctor.map_id P]
  exact Category.id_comp _

def normalizedRecovery {U V : C} {R : Sieve U} (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) :
    Bundle.reindex (D.obj (index R f hf)) ((sectionParameter J).map (𝟙 V)) ⟶
      Bundle.reindex (descendedPrincipal hR D) ((sectionParameter J).map f) :=
  ((pseudofunctor G).mapId (.mk (op V))).hom.toNatTrans.app (D.obj (index R f hf)) ≫
    recoveryMap hR D f hf

theorem pullHom_normalizedRecovery {U V W : C} {R : Sieve U}
    (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f) (k : W ⟶ V) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (normalizedRecovery hR D f hf) k k (k ≫ f) (Category.comp_id _) rfl =
      recoveryAlong hR D f hf k := by
  unfold normalizedRecovery
  erw [pullHom_normalized (pseudofunctor G) f (recoveryMap hR D f hf) k (k ≫ f) rfl]
  simp only [mapComp'_eq, eqToIso.inv, Cat.eqToHom_app]
  rfl


def recoveredValue {U W : C} {R : Sieve U} (hR : R ∈ J U) (D : Data (G := G) R)
    (q : W ⟶ U) (hq : R q) (m : G.Section (op W)) :
    localValue D (parameterPoint q hq m) ≃ fiber (descendedPrincipal hR D) q m :=
  (recoveryAt hR D (parameterPoint q hq m)).trans
    (parameterFiberEquiv (descendedPrincipal hR D) (parameterPoint q hq m))

theorem normalizedRecovery_value {U V W : C} {R : Sieve U}
    (hR : R ∈ J U) (D : Data (G := G) R) (f : V ⟶ U) (hf : R f)
    (k : W ⟶ V) (q : W ⟶ U) (hq : R q) (hk : k ≫ f = q)
    (m : G.Section (op W)) (p : fiber (D.obj (index R f hf)) k m) :
    evaluate (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (normalizedRecovery hR D f hf) k k q (Category.comp_id _) hk) m p =
    recoveredValue hR D q hq m
      (evaluate (D.hom q k (𝟙 W) (i₁ := index R f hf) (i₂ := index R q hq)
        hk (Category.id_comp _)) m p) := by
  subst q
  rw [pullHom_normalizedRecovery]
  exact recoveryAlong_value hR D f hf k m p

theorem nativePullHom_comp {U V W Y T : C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a,b})
    {P : F.obj (.mk (op U))} {Q : F.obj (.mk (op V))} {B : F.obj (.mk (op W))}
    {f : Y ⟶ U} {g : Y ⟶ V} {h : Y ⟶ W}
    (α : (F.map f.op.toLoc).toFunctor.obj P ⟶ (F.map g.op.toLoc).toFunctor.obj Q)
    (β : (F.map g.op.toLoc).toFunctor.obj Q ⟶ (F.map h.op.toLoc).toFunctor.obj B)
    (k : T ⟶ Y) (kf : T ⟶ U) (kg : T ⟶ V) (kh : T ⟶ W)
    (hf : k ≫ f = kf) (hg : k ≫ g = kg) (hh : k ≫ h = kh) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) (α ≫ β) k kf kh hf hh =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) α k kf kg hf hg ≫
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) β k kg kh hg hh := by
  let e := Cat.Hom.toNatIso (F.mapComp' g.op.toLoc k.op.toLoc kg.op.toLoc
    (by subst kg; rfl))
  have hc : e.inv.app Q ≫ e.hom.app Q = 𝟙 _ := e.inv_hom_id_app Q
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  change _ = _ ≫ _ ≫ e.inv.app Q ≫ e.hom.app Q ≫ _ ≫ _
  rw [← Category.assoc (e.inv.app Q) (e.hom.app Q), hc, Category.id_comp]


theorem normalizedRecovery_comm {U V W Y : C} {R : Sieve U}
    (hR : R ∈ J U) (D : Data (G := G) R)
    (f : V ⟶ U) (hf : R f) (g : W ⟶ U) (hg : R g)
    (q : Y ⟶ U) (k : Y ⟶ V) (l : Y ⟶ W) (hk : k ≫ f = q) (hl : l ≫ g = q) :
    D.hom q k l (i₁ := index R f hf) (i₂ := index R g hg) hk hl ≫
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
        (normalizedRecovery hR D g hg) l l q (Category.comp_id _) hl =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (normalizedRecovery hR D f hf) k k q (Category.comp_id _) hk := by
  apply evaluate_ext (P := D.obj (index R f hf)) (Q := descendedPrincipal hR D) (f := k) (g := q)
  intro T t m p
  let hq : R q := hk ▸ R.downward_closed hf k
  have htk : (t ≫ k) ≫ f = t ≫ q := by rw [Category.assoc, hk]
  have htl : (t ≫ l) ≫ g = t ≫ q := by rw [Category.assoc, hl]
  have hc := nativePullHom_comp (pseudofunctor G)
    (P := D.obj (index R f hf)) (Q := D.obj (index R g hg))
    (B := descendedPrincipal hR D) (f := k) (g := l) (h := q)
    (D.hom q k l (i₁ := index R f hf) (i₂ := index R g hg) hk hl)
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := pseudofunctor G)
      (normalizedRecovery hR D g hg) l l q (Category.comp_id _) hl)
    t (t ≫ k) (t ≫ l) (t ≫ q) rfl rfl rfl
  apply (congrArg (fun a => evaluate a m p) hc).trans
  rw [D.pullHom_hom t q (t ≫ q) rfl k l hk hl (t ≫ k) (t ≫ l) rfl rfl
    (i₁ := index R f hf) (i₂ := index R g hg)]
  rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom,
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom, evaluate_comp]
  rw [normalizedRecovery_value hR D g hg (t ≫ l) (t ≫ q) (R.downward_closed hq t) htl,
    normalizedRecovery_value hR D f hf (t ≫ k) (t ≫ q) (R.downward_closed hq t) htk]
  congr 1
  rw [← evaluate_comp]
  rw [D.hom_comp (t ≫ q) (t ≫ k) (t ≫ l) (𝟙 T) htk htl (Category.id_comp _)
    (i₁ := index R f hf) (i₂ := index R g hg) (i₃ := index R (t ≫ q) (R.downward_closed hq t))]

theorem comm_of_normalized {U V W Y : C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a,b})
    {P : F.obj (.mk (op V))} {Q : F.obj (.mk (op W))} {B : F.obj (.mk (op U))}
    (f : V ⟶ U) (g : W ⟶ U) (q : Y ⟶ U) (k : Y ⟶ V) (l : Y ⟶ W)
    (hk : k ≫ f = q) (hl : l ≫ g = q)
    (α : P ⟶ (F.map f.op.toLoc).toFunctor.obj B)
    (β : Q ⟶ (F.map g.op.toLoc).toFunctor.obj B)
    (t : (F.map k.op.toLoc).toFunctor.obj P ⟶ (F.map l.op.toLoc).toFunctor.obj Q)
    (hc : t ≫ Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
      ((F.mapId (.mk (op W))).hom.toNatTrans.app Q ≫ β) l l q (Category.comp_id _) hl =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
      ((F.mapId (.mk (op V))).hom.toNatTrans.app P ≫ α) k k q (Category.comp_id _) hk) :
    (F.map k.op.toLoc).toFunctor.map α ≫
      (F.mapComp' f.op.toLoc k.op.toLoc q.op.toLoc (by simp [← hk])).inv.toNatTrans.app B ≫
      (F.mapComp' g.op.toLoc l.op.toLoc q.op.toLoc (by simp [← hl])).hom.toNatTrans.app B =
      t ≫ (F.map l.op.toLoc).toFunctor.map β := by
  rw [pullHom_normalized F g β l q hl, pullHom_normalized F f α k q hk] at hc
  let e := Cat.Hom.toNatIso (F.mapComp' g.op.toLoc l.op.toLoc q.op.toLoc (by simp [← hl]))
  have he := e.inv_hom_id_app B
  have hh := congrArg (fun a => a ≫ e.hom.app B) hc
  simp only [Category.assoc] at hh
  change t ≫ (F.map l.op.toLoc).toFunctor.map β ≫ e.inv.app B ≫ e.hom.app B = _ at hh
  erw [he, Category.comp_id] at hh
  exact hh.symm

def descentIsoOfNormalized {U : C} {ι : Type*} {X : ι → C}
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a,b}) (f : ∀ i, X i ⟶ U)
    (D : F.DescentData f) (B : F.obj (.mk (op U)))
    (e : ∀ i, D.obj i ≅ (F.map (f i).op.toLoc).toFunctor.obj B)
    (h : ∀ {Y : C} (q : Y ⟶ U) (i j : ι) (k : Y ⟶ X i) (l : Y ⟶ X j)
      (hk : k ≫ f i = q) (hl : l ≫ f j = q),
      D.hom q k l hk hl ≫ Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
        ((F.mapId (.mk (op (X j)))).hom.toNatTrans.app (D.obj j) ≫ (e j).hom)
          l l q (Category.comp_id _) hl =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
        ((F.mapId (.mk (op (X i)))).hom.toNatTrans.app (D.obj i) ≫ (e i).hom)
          k k q (Category.comp_id _) hk) :
    D ≅ (F.toDescentData f).obj B :=
  Pseudofunctor.DescentData.isoMk e (fun {_Y} q {i} {j} k l hk hl =>
    comm_of_normalized F (f i) (f j) q k l hk hl (e i).hom (e j).hom
      (D.hom q k l hk hl) (h q i j k l hk hl))

def descentRecoveryIso {U : C} {R : Sieve U} (hR : R ∈ J U) (D : Data (G := G) R) :
    D ≅ ((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).obj
      (descendedPrincipal hR D) :=
  descentIsoOfNormalized (pseudofunctor G) (fun i : R.arrows.category => i.obj.hom)
    D (descendedPrincipal hR D) (fun i => recoveryIso hR D i.obj.hom i.property)
    (fun {_Y} q i j k l hk hl =>
      normalizedRecovery_comm hR D i.obj.hom i.property j.obj.hom j.property q k l hk hl)

theorem descent_essSurj {U : C} {R : Sieve U} (hR : R ∈ J U) :
    ((pseudofunctor G).toDescentData (fun i : R.arrows.category => i.obj.hom)).EssSurj where
  mem_essImage D := ⟨descendedPrincipal hR D, ⟨(descentRecoveryIso hR D).symm⟩⟩

end SquareKit.SheafGroupoid.OriginalSite.Descent

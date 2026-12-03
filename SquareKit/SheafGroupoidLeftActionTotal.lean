import SquareKit.SheafGroupoidBibundle
import SquareKit.SheafGroupoidBundlePullback
import SquareKit.SheafGroupoidBundleFromTotal

/-! The actual total-space left action, retaining its source arrow and both anchors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory Opposite Limits
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G H : Operations J} [G.Laws] [H.Laws] (P : Principal H G.objects) (L : LeftAction P)

abbrev LeftActionDomain := reindex P G.source

/-- Re-express the actual arrow in the existing arrow-context display. -/
def leftContext : total (LeftActionDomain P) ⟶ total (reindex P (BalancedAction.arrowSource G)) :=
  (reindex_isPullback P (BalancedAction.arrowSource G)).lift
    (reindexTotalMap P G.source)
    (projection (LeftActionDomain P) ≫ (BalancedAction.arrowContextIso G).inv) (by
      rw [reindexTotalMap_projection, Category.assoc,
        ← BalancedAction.arrowContextIso_source (G := G), Iso.inv_hom_id_assoc])

def leftActionTotal : total (LeftActionDomain P) ⟶ total P :=
  leftContext P ≫ (BalancedAction.leftOnP P L).totalMap ≫
    reindexTotalMap P (BalancedAction.arrowTarget G)

theorem leftActionTotal_projection : leftActionTotal P L ≫ projection P =
    projection (LeftActionDomain P) ≫ G.target := by
  rw [leftActionTotal, Category.assoc, Category.assoc, reindexTotalMap_projection,
    ← Category.assoc (BalancedAction.leftOnP P L).totalMap,
    Map.totalMap_projection, ← Category.assoc]
  have h : leftContext P ≫ projection (reindex P (BalancedAction.arrowSource G)) =
      projection (LeftActionDomain P) ≫ (BalancedAction.arrowContextIso G).inv :=
    (reindex_isPullback P (BalancedAction.arrowSource G)).lift_snd _ _ _
  rw [h, Category.assoc, ← BalancedAction.arrowContextIso_target (G := G), Iso.inv_hom_id_assoc]

theorem leftActionTotal_anchor : leftActionTotal P L ≫ anchor P =
    reindexTotalMap P G.source ≫ anchor P := by
  have h : (BalancedAction.leftOnP P L).totalMap ≫
      reindexTotalMap P (BalancedAction.arrowTarget G) ≫ anchor P =
      reindexTotalMap P (BalancedAction.arrowSource G) ≫ anchor P := rfl
  rw [leftActionTotal, Category.assoc, Category.assoc, h, ← Category.assoc]
  exact congrArg (· ≫ anchor P) ((reindex_isPullback P (BalancedAction.arrowSource G)).lift_fst _ _ _)

omit [G.Laws] in
theorem leftContext_apply {U : Cᵒᵖ} (g : G.arrows.obj.obj U) (k : H.objects.obj.obj U)
    (z : Fiber H G.objects P.family (G.objects.obj.elementsMk U (G.source.hom.app U g)) ⟨k⟩) :
    (leftContext P).hom.app U ⟨(g,k),z⟩ =
      ⟨(((BalancedAction.arrowContextIso G).inv.hom.app U g,k)),z⟩ := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback
    (reindex_isPullback P (BalancedAction.arrowSource G)) U)
  · exact congrArg (fun f : total (LeftActionDomain P) ⟶ total P => f.hom.app U ⟨(g,k),z⟩)
      ((reindex_isPullback P (BalancedAction.arrowSource G)).lift_fst _ _ _)
  · exact congrArg (fun f : total (LeftActionDomain P) ⟶ BalancedAction.arrowContext G => f.hom.app U ⟨(g,k),z⟩)
      ((reindex_isPullback P (BalancedAction.arrowSource G)).lift_snd _ _ _)

/-- The total map acts by the given left action on every site-stage fiber. -/
theorem leftActionTotal_apply {U : Cᵒᵖ} (g : G.arrows.obj.obj U) (k : H.objects.obj.obj U)
    (z : Fiber H G.objects P.family (G.objects.obj.elementsMk U (G.source.hom.app U g)) ⟨k⟩) :
    (leftActionTotal P L).hom.app U ⟨(g,k),z⟩ =
      ⟨(G.target.hom.app U g,k),
        L.act (BalancedAction.arrowAt G ((BalancedAction.arrowContextIso G).inv.hom.app U g)) ⟨k⟩ z⟩ := by
  change (reindexTotalMap P (BalancedAction.arrowTarget G)).hom.app U
    ((BalancedAction.leftOnP P L).totalMap.hom.app U ((leftContext P).hom.app U ⟨(g,k),z⟩)) = _
  rw [leftContext_apply]
  rfl

def leftContextBack : total (reindex P (BalancedAction.arrowSource G)) ⟶ total (LeftActionDomain P) :=
  (reindex_isPullback P G.source).lift (reindexTotalMap P (BalancedAction.arrowSource G))
    (projection (reindex P (BalancedAction.arrowSource G)) ≫ (BalancedAction.arrowContextIso G).hom) (by
      rw [reindexTotalMap_projection, Category.assoc, BalancedAction.arrowContextIso_source])

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftContextBack_first :
    leftContextBack P ≫ reindexTotalMap P G.source = reindexTotalMap P (BalancedAction.arrowSource G) :=
  (reindex_isPullback P G.source).lift_fst _ _ _
omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftContextBack_second :
    leftContextBack P ≫ projection (LeftActionDomain P) =
      projection (reindex P (BalancedAction.arrowSource G)) ≫ (BalancedAction.arrowContextIso G).hom :=
  (reindex_isPullback P G.source).lift_snd _ _ _

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftContext_first :
    leftContext P ≫ reindexTotalMap P (BalancedAction.arrowSource G) = reindexTotalMap P G.source :=
  (reindex_isPullback P (BalancedAction.arrowSource G)).lift_fst _ _ _
omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftContext_second :
    leftContext P ≫ projection (reindex P (BalancedAction.arrowSource G)) =
      projection (LeftActionDomain P) ≫ (BalancedAction.arrowContextIso G).inv :=
  (reindex_isPullback P (BalancedAction.arrowSource G)).lift_snd _ _ _

omit [G.Laws] in
@[simp] theorem leftContextBack_context : leftContextBack P ≫ leftContext P = 𝟙 _ := by
  apply (reindex_isPullback P (BalancedAction.arrowSource G)).hom_ext
  · simp
  · simp

/-- A left-action input specified by the actual section arrow and original fiber. -/
def leftPair {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k) : (total (LeftActionDomain P)).obj.obj U :=
  (leftContextBack P).hom.app U ⟨((⟨(m.val,n.val),⟨(G.sectionArrowEquiv m n g).val,
      Prod.ext (G.sectionArrowEquiv m n g).property.1 (G.sectionArrowEquiv m n g).property.2⟩⟩,k.val)),z⟩

theorem leftPair_first {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k) :
    (reindexTotalMap P G.source).hom.app U (leftPair P g k z) = ⟨(m.val,k.val),z⟩ :=
  congrArg (fun f : total (reindex P (BalancedAction.arrowSource G)) ⟶ total P =>
    f.hom.app U ⟨((⟨(m.val,n.val),⟨(G.sectionArrowEquiv m n g).val,
      Prod.ext (G.sectionArrowEquiv m n g).property.1 (G.sectionArrowEquiv m n g).property.2⟩⟩,k.val)),z⟩) (leftContextBack_first P)

theorem leftPair_second {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k) :
    (projection (LeftActionDomain P)).hom.app U (leftPair P g k z) = sectionEquiv g.map :=
  congrArg (fun f : total (reindex P (BalancedAction.arrowSource G)) ⟶ G.arrows =>
    f.hom.app U ⟨((⟨(m.val,n.val),⟨(G.sectionArrowEquiv m n g).val,
      Prod.ext (G.sectionArrowEquiv m n g).property.1 (G.sectionArrowEquiv m n g).property.2⟩⟩,k.val)),z⟩) (leftContextBack_second P)

theorem leftActionTotal_pair {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k) :
    (leftActionTotal P L).hom.app U (leftPair P g k z) = ⟨(n.val,k.val),L.act g k z⟩ := by
  have hc : leftContextBack P ≫ leftActionTotal P L =
      (BalancedAction.leftOnP P L).totalMap ≫ reindexTotalMap P (BalancedAction.arrowTarget G) := by
    rw [leftActionTotal, ← Category.assoc, leftContextBack_context, Category.id_comp]
  have he := congrArg (fun f : total (reindex P (BalancedAction.arrowSource G)) ⟶ total P =>
    f.hom.app U ⟨((⟨(m.val,n.val),⟨(G.sectionArrowEquiv m n g).val,
      Prod.ext (G.sectionArrowEquiv m n g).property.1 (G.sectionArrowEquiv m n g).property.2⟩⟩,k.val)),z⟩) hc
  refine he.trans ?_
  change (⟨(n.val,k.val),L.act ((G.sectionArrowEquiv m n).symm ((G.sectionArrowEquiv m n) g)) k z⟩ :
    (total P).obj.obj U) = _
  simp only [Equiv.symm_apply_apply]

/-- Insert the actual identity arrow over a total-space section. -/
def leftUnitInput : total P ⟶ total (LeftActionDomain P) :=
  (reindex_isPullback P G.source).lift (𝟙 _) (projection P ≫ G.unit) (by
    simp only [Category.id_comp, Category.assoc, G.unit_source, Category.comp_id])

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftUnitInput_first :
    leftUnitInput P ≫ reindexTotalMap P G.source = 𝟙 _ :=
  (reindex_isPullback P G.source).lift_fst _ _ _

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftUnitInput_second :
    leftUnitInput P ≫ projection (LeftActionDomain P) = projection P ≫ G.unit :=
  (reindex_isPullback P G.source).lift_snd _ _ _

theorem leftUnitInput_apply {U : Cᵒᵖ} (m : G.Section U) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k) :
    (leftUnitInput P).hom.app U ⟨(m.val,k.val),z⟩ = leftPair P (𝟙 m) k z := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback (reindex_isPullback P G.source) U)
  · exact (congrArg (fun f : total P ⟶ total P => f.hom.app U ⟨(m.val,k.val),z⟩)
      (leftUnitInput_first P)).trans (leftPair_first P (𝟙 m) k z).symm
  · refine (congrArg (fun f : total P ⟶ G.arrows => f.hom.app U ⟨(m.val,k.val),z⟩)
      (leftUnitInput_second P)).trans ?_
    rw [leftPair_second]
    change G.unit.hom.app U m.val = sectionEquiv ((Operations.Section.represent G m).map ≫ G.unit)
    rw [sectionEquiv_comp]
    change _ = G.unit.hom.app U (sectionEquiv (sectionEquiv.symm m.val))
    rw [Equiv.apply_symm_apply]

theorem leftUnitInput_action : leftUnitInput P ≫ leftActionTotal P L = 𝟙 _ := by
  ext U x
  rcases x with ⟨⟨m,k⟩,z⟩
  change (leftActionTotal P L).hom.app U ((leftUnitInput P).hom.app U ⟨(m,k),z⟩) = _
  rw [leftUnitInput_apply P ⟨m⟩ ⟨k⟩ z, leftActionTotal_pair, L.identity]
  rfl

section Generalized
variable {T : Sheaf J (Type (max u v))}

def leftInput (e : T ⟶ total P) {m n : G.Object T} (g : G.Arrow m n)
    (he : e ≫ projection P = m.map) : T ⟶ total (LeftActionDomain P) :=
  (reindex_isPullback P G.source).lift e g.map (he.trans g.source.symm)

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftInput_first (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) :
    leftInput P e g he ≫ reindexTotalMap P G.source = e :=
  (reindex_isPullback P G.source).lift_fst _ _ _

omit [G.Laws] in
@[reassoc (attr := simp)] theorem leftInput_second (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) :
    leftInput P e g he ≫ projection (LeftActionDomain P) = g.map :=
  (reindex_isPullback P G.source).lift_snd _ _ _

def leftAct (e : T ⟶ total P) {m n : G.Object T} (g : G.Arrow m n)
    (he : e ≫ projection P = m.map) : T ⟶ total P :=
  leftInput P e g he ≫ leftActionTotal P L

theorem leftAct_projection (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) :
    leftAct P L e g he ≫ projection P = n.map := by
  rw [leftAct, Category.assoc, leftActionTotal_projection, ← Category.assoc, leftInput_second]
  exact g.target

theorem leftInput_evaluate {U : Cᵒᵖ} (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) (x : T.obj.obj U) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection (FromTotal.stageObject x m)) k)
    (hz : e.hom.app U x = ⟨((FromTotal.stageObject x m).val,k.val),z⟩) :
    (leftInput P e g he).hom.app U x = leftPair P (FromTotal.stageArrow x g) k z := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback (reindex_isPullback P G.source) U)
  · exact (congrArg (fun f : T ⟶ total P => f.hom.app U x) (leftInput_first P e g he)).trans
      (hz.trans (leftPair_first P (FromTotal.stageArrow x g) k z).symm)
  · refine (congrArg (fun f : T ⟶ G.arrows => f.hom.app U x) (leftInput_second P e g he)).trans ?_
    rw [leftPair_second]
    change _ = sectionEquiv (sectionEquiv.symm _)
    rw [Equiv.apply_symm_apply]

theorem leftAct_evaluate {U : Cᵒᵖ} (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) (x : T.obj.obj U) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection (FromTotal.stageObject x m)) k)
    (hz : e.hom.app U x = ⟨((FromTotal.stageObject x m).val,k.val),z⟩) :
    (leftAct P L e g he).hom.app U x =
      ⟨((FromTotal.stageObject x n).val,k.val),L.act (FromTotal.stageArrow x g) k z⟩ := by
  change (leftActionTotal P L).hom.app U ((leftInput P e g he).hom.app U x) = _
  rw [leftInput_evaluate P e g he x k z hz, leftActionTotal_pair]

omit [G.Laws] in
theorem stageArrow_map {U : Cᵒᵖ} (x : T.obj.obj U) {m n : G.Object T}
    (g : G.Arrow m n) : (FromTotal.stageArrow x g).map = sectionEquiv.symm x ≫ g.map := by
  apply sectionEquiv.injective
  rw [sectionEquiv_comp]
  change sectionEquiv (sectionEquiv.symm _) = _
  simp only [Equiv.apply_symm_apply]

omit [G.Laws] in
theorem stageArrow_comp {U : Cᵒᵖ} (x : T.obj.obj U) {m n q : G.Object T}
    (g : G.Arrow m n) (h : G.Arrow n q) :
    FromTotal.stageArrow x (g.comp G h) = (FromTotal.stageArrow x g).comp G (FromTotal.stageArrow x h) := by
  apply Operations.Arrow.ext
  rw [stageArrow_map]
  simp only [Operations.Arrow.comp, stageArrow_map]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

theorem leftAct_comp (e : T ⟶ total P) {m n q : G.Object T}
    (g : G.Arrow m n) (h : G.Arrow n q) (he : e ≫ projection P = m.map) :
    leftAct P L e (g.comp G h) he =
      leftAct P L (leftAct P L e g he) h (leftAct_projection P L e g he) := by
  ext U x
  change (leftAct P L e (g.comp G h) he).hom.app U x =
    (leftAct P L (leftAct P L e g he) h (leftAct_projection P L e g he)).hom.app U x
  rcases hh : e.hom.app U x with ⟨⟨a,k⟩,z⟩
  have ha := congrArg (fun f : T ⟶ G.objects => f.hom.app U x) he
  change (projection P).hom.app U (e.hom.app U x) = m.map.hom.app U x at ha
  rw [hh] at ha
  change a = m.map.hom.app U x at ha
  subst a
  rw [leftAct_evaluate P L e (g.comp G h) he x ⟨k⟩ z hh]
  rw [leftAct_evaluate P L (leftAct P L e g he) h (leftAct_projection P L e g he) x ⟨k⟩
    (L.act (FromTotal.stageArrow x g) ⟨k⟩ z) (leftAct_evaluate P L e g he x ⟨k⟩ z hh)]
  rw [stageArrow_comp, L.comp]
  rfl

theorem leftAct_anchor (e : T ⟶ total P) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) :
    leftAct P L e g he ≫ anchor P = e ≫ anchor P := by
  rw [leftAct, Category.assoc, leftActionTotal_anchor, ← Category.assoc, leftInput_first]

theorem leftAct_natural {S : Sheaf J (Type (max u v))} (f : S ⟶ T)
    (e : T ⟶ total P) {m n : G.Object T} (g : G.Arrow m n)
    (he : e ≫ projection P = m.map) :
    leftAct P L (f ≫ e) (Operations.Arrow.restrict G f g)
      ((Category.assoc f e (projection P)).trans (congrArg (f ≫ ·) he)) = f ≫ leftAct P L e g he := by
  have hi : leftInput P (f ≫ e) (Operations.Arrow.restrict G f g)
      ((Category.assoc f e (projection P)).trans (congrArg (f ≫ ·) he)) =
      f ≫ leftInput P e g he := by
    apply (reindex_isPullback P G.source).hom_ext
    · exact (leftInput_first P _ _ _).trans
        ((Category.assoc f _ _).trans (congrArg (f ≫ ·) (leftInput_first P e g he))).symm
    · exact (leftInput_second P _ _ _).trans
        ((Category.assoc f _ _).trans (congrArg (f ≫ ·) (leftInput_second P e g he))).symm
  exact (congrArg (· ≫ leftActionTotal P L) hi).trans (Category.assoc _ _ _)

theorem leftAct_congr {e f : T ⟶ total P} {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ projection P = m.map) (hf : f ≫ projection P = m.map)
    (h : e = f) : leftAct P L e g he = leftAct P L f g hf := by
  subst f
  rfl

def rightPair {U : Cᵒᵖ} (m : G.Section U) {k l : H.Section U} (h : k ⟶ l)
    (z : Fiber H G.objects P.family (atSection m) l) : (total (ActionDomain P)).obj.obj U :=
  ⟨(⟨(m.val,l.val),z⟩,k.val),
    (regularFiberEquiv H (localObject P) ((total P).obj.elementsMk U ⟨(m.val,l.val),z⟩) k).symm h⟩

omit [G.Laws] in
theorem rightPair_first {U : Cᵒᵖ} (m : G.Section U) {k l : H.Section U} (h : k ⟶ l)
    (z : Fiber H G.objects P.family (atSection m) l) :
    (projection (ActionDomain P)).hom.app U (rightPair P m h z) = ⟨(m.val,l.val),z⟩ := rfl

omit [G.Laws] in
theorem rightPair_arrow {U : Cᵒᵖ} (m : G.Section U) {k l : H.Section U} (h : k ⟶ l)
    (z : Fiber H G.objects P.family (atSection m) l) :
    (regularArrowProjection H (localObject P)).hom.app U (rightPair P m h z) = sectionEquiv h.map := rfl

omit [G.Laws] in
theorem actionTotal_rightPair {U : Cᵒᵖ} (m : G.Section U) {k l : H.Section U} (h : k ⟶ l)
    (z : Fiber H G.objects P.family (atSection m) l) :
    (actionTotal P).hom.app U (rightPair P m h z) = ⟨(m.val,k.val),P.act (atSection m) h z⟩ := by
  change (⟨(m.val,k.val), P.act (atSection m)
    ((regularFiberEquiv H (localObject P) ((total P).obj.elementsMk U ⟨(m.val,l.val),z⟩) k)
      ((regularFiberEquiv H (localObject P) ((total P).obj.elementsMk U ⟨(m.val,l.val),z⟩) k).symm h)) z⟩ :
    (total P).obj.obj U) = _
  rw [Equiv.apply_symm_apply]

def rightAct (e : T ⟶ total P) {k l : H.Object T} (h : H.Arrow k l)
    (he : e ≫ anchor P = l.map) : T ⟶ total P :=
  regularLift H (localObject P) e h.map (he.trans h.target.symm) ≫ actionTotal P

omit [G.Laws] in
theorem rightAct_projection (e : T ⟶ total P) {k l : H.Object T} (h : H.Arrow k l)
    (he : e ≫ anchor P = l.map) : rightAct P e h he ≫ projection P = e ≫ projection P := by
  rw [rightAct, Category.assoc, actionTotal_projection, ← Category.assoc, regularLift_projection]

omit [G.Laws] in
theorem rightInput_evaluate {U : Cᵒᵖ} (e : T ⟶ total P) {k l : H.Object T} (h : H.Arrow k l)
    (he : e ≫ anchor P = l.map) (x : T.obj.obj U) (m : G.Section U)
    (z : Fiber H G.objects P.family (atSection m) (FromTotal.stageObject x l))
    (hz : e.hom.app U x = ⟨(m.val,(FromTotal.stageObject x l).val),z⟩) :
    (regularLift H (localObject P) e h.map (he.trans h.target.symm)).hom.app U x =
      rightPair P m (FromTotal.stageArrow x h) z := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback (regular_isPullback H (localObject P)) U)
  · exact hz
  · erw [rightPair_arrow P m (FromTotal.stageArrow x h) z]
    change _ = sectionEquiv (sectionEquiv.symm _)
    rw [Equiv.apply_symm_apply]
    rfl

omit [G.Laws] in
theorem rightAct_evaluate {U : Cᵒᵖ} (e : T ⟶ total P) {k l : H.Object T} (h : H.Arrow k l)
    (he : e ≫ anchor P = l.map) (x : T.obj.obj U) (m : G.Section U)
    (z : Fiber H G.objects P.family (atSection m) (FromTotal.stageObject x l))
    (hz : e.hom.app U x = ⟨(m.val,(FromTotal.stageObject x l).val),z⟩) :
    (rightAct P e h he).hom.app U x =
      ⟨(m.val,(FromTotal.stageObject x k).val),P.act (atSection m) (FromTotal.stageArrow x h) z⟩ := by
  change (actionTotal P).hom.app U ((regularLift H (localObject P) e h.map (he.trans h.target.symm)).hom.app U x) = _
  rw [rightInput_evaluate P e h he x m z hz, actionTotal_rightPair]

theorem leftAct_rightAct (e : T ⟶ total P) {a b : G.Object T} (g : G.Arrow a b)
    {k l : H.Object T} (h : H.Arrow k l) (hg : e ≫ projection P = a.map)
    (hh : e ≫ anchor P = l.map) :
    leftAct P L (rightAct P e h hh) g ((rightAct_projection P e h hh).trans hg) =
      rightAct P (leftAct P L e g hg) h ((leftAct_anchor P L e g hg).trans hh) := by
  ext U x
  change (leftAct P L (rightAct P e h hh) g ((rightAct_projection P e h hh).trans hg)).hom.app U x =
    (rightAct P (leftAct P L e g hg) h ((leftAct_anchor P L e g hg).trans hh)).hom.app U x
  rcases hz : e.hom.app U x with ⟨⟨aa,ll⟩,z⟩
  have ha := congrArg (fun f : T ⟶ G.objects => f.hom.app U x) hg
  have hl := congrArg (fun f : T ⟶ H.objects => f.hom.app U x) hh
  change (projection P).hom.app U (e.hom.app U x) = a.map.hom.app U x at ha
  change (anchor P).hom.app U (e.hom.app U x) = l.map.hom.app U x at hl
  rw [hz] at ha hl
  change aa = a.map.hom.app U x at ha
  change ll = l.map.hom.app U x at hl
  subst aa
  subst ll
  rw [leftAct_evaluate P L (rightAct P e h hh) g ((rightAct_projection P e h hh).trans hg)
    x (FromTotal.stageObject x k) (P.act (atSection (FromTotal.stageObject x a)) (FromTotal.stageArrow x h) z)
    (rightAct_evaluate P e h hh x (FromTotal.stageObject x a) z hz)]
  rw [rightAct_evaluate P (leftAct P L e g hg) h ((leftAct_anchor P L e g hg).trans hh)
    x (FromTotal.stageObject x b) (L.act (FromTotal.stageArrow x g) (FromTotal.stageObject x l) z)
    (leftAct_evaluate P L e g hg x (FromTotal.stageObject x l) z hz)]
  rw [L.commute]

omit [G.Laws] in
theorem rightAct_congr {e f : T ⟶ total P} {k l : H.Object T}
    (h : H.Arrow k l) (he : e ≫ anchor P = l.map) (hf : f ≫ anchor P = l.map)
    (hh : e = f) : rightAct P e h he = rightAct P f h hf := by
  subst f
  rfl

theorem leftInput_section {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k)
    (e : (sectionParameter J).obj U.unop ⟶ total P)
    (he : e ≫ projection P = (m.represent G).map)
    (hz : sectionEquiv e = ⟨(m.val,k.val),z⟩) :
    sectionEquiv (leftInput P e g he) = leftPair P g k z := by
  apply Types.ext_of_isPullback (SheafImage.sections_isPullback (reindex_isPullback P G.source) U)
  · rw [← sectionEquiv_comp, leftInput_first]
    exact hz.trans (leftPair_first P g k z).symm
  · rw [← sectionEquiv_comp, leftInput_second]
    exact (leftPair_second P g k z).symm

theorem leftAct_section {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects P.family (atSection m) k)
    (e : (sectionParameter J).obj U.unop ⟶ total P)
    (he : e ≫ projection P = (m.represent G).map)
    (hz : sectionEquiv e = ⟨(m.val,k.val),z⟩) :
    sectionEquiv (leftAct P L e g he) = ⟨(n.val,k.val),L.act g k z⟩ := by
  rw [leftAct, sectionEquiv_comp, leftInput_section P g k z e he hz, leftActionTotal_pair]

end Generalized
end SquareKit.SheafGroupoid.Bundle

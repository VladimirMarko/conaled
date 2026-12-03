import SquareKit.SheafGroupoidBundleFromTotal
import SquareKit.SheafGroupoidBibundle

/-! Commuting generalized actions induce the existing split-family left action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle.FromTotal
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (G H : Operations J) [G.Laws] [H.Laws]
  {E : Sheaf J (Type (max u v))} (p : E ⟶ G.objects) (a : E ⟶ H.objects)
  (R : Action H p a)

/-- This all-stage adapter is derived by geometric clients from actual action domains. -/
structure LeftAction where
  act {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ p = m.map) : T ⟶ E
  projection : ∀ {T} (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n) he,
    act e g he ≫ p = n.map
  anchor : ∀ {T} (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n) he,
    act e g he ≫ a = e ≫ a
  act_id : ∀ {T} (e : T ⟶ E), act e (Operations.Arrow.ident G ⟨e ≫ p⟩) rfl = e
  act_comp : ∀ {T} (e : T ⟶ E) {m n q : G.Object T}
    (g : G.Arrow m n) (h : G.Arrow n q) he,
    act e (g.comp G h) he = act (act e g he) h (projection e g he)
  natural : ∀ {T U} (r : U ⟶ T) (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) he,
    act (r ≫ e) (Operations.Arrow.restrict G r g)
      (by change (r ≫ e) ≫ p = r ≫ m.map; rw [Category.assoc, he]) = r ≫ act e g he
  commute : ∀ {T} (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n)
    {k l : H.Object T} (h : H.Arrow k l) hg hh,
    act (R.act e h hh) g ((R.projection e h hh).trans hg) =
      R.act (act e g hg) h ((anchor e g hg).trans hh)

namespace LeftAction
variable {G H p a R} (L : LeftAction G H p a R)

omit [G.Laws] in
private theorem object_ext {T : Sheaf J (Type (max u v))} {m n : G.Object T}
    (h : m.map = n.map) : m = n := by cases m; cases n; cases h; rfl

omit [H.Laws] in
omit [G.Laws] in
theorem act_congr {T : Sheaf J (Type (max u v))} {e e' : T ⟶ E}
    {m n m' n' : G.Object T} (g : G.Arrow m n) (g' : G.Arrow m' n')
    (he : e ≫ p = m.map) (he' : e' ≫ p = m'.map)
    (ee : e = e') (gg : g.map = g'.map) : L.act e g he = L.act e' g' he' := by
  subst e'
  have hm : m = m' := object_ext (g.source.symm.trans ((congrArg (· ≫ G.source) gg).trans g'.source))
  have hn : n = n' := object_ext (g.target.symm.trans ((congrArg (· ≫ G.target) gg).trans g'.target))
  cases hm
  cases hn
  cases Operations.Arrow.ext G g g' gg
  rfl

omit [H.Laws] in
omit [G.Laws] in
theorem act_ident {T : Sheaf J (Type (max u v))} (e : T ⟶ E) (m : G.Object T)
    (he : e ≫ p = m.map) : L.act e (Operations.Arrow.ident G m) he = e := by
  have hm : m = ⟨e ≫ p⟩ := object_ext he.symm
  cases hm
  exact L.act_id e

def fiberAct {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) k) :
    Fiber H G.objects (family H p a) (atSection n) k :=
  (fiberEquiv H p a (atSection n) k).symm
    ⟨L.act (fiberEquiv H p a (atSection m) k z).val g (fiberEquiv H p a (atSection m) k z).property.1,
      L.projection _ g _, (L.anchor _ g _).trans (fiberEquiv H p a (atSection m) k z).property.2⟩

omit [H.Laws] in
@[simp] theorem fiberAct_value {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) k) :
    (fiberEquiv H p a (atSection n) k (L.fiberAct g k z)).val =
      L.act (fiberEquiv H p a (atSection m) k z).val g (fiberEquiv H p a (atSection m) k z).property.1 := by
  simp only [fiberAct, Equiv.apply_symm_apply]

omit [H.Laws] in
theorem fiberAct_id {U : Cᵒᵖ} (m : G.Section U) (k : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) k) : L.fiberAct (𝟙 m) k z = z := by
  apply (fiberEquiv H p a (atSection m) k).injective
  apply Subtype.ext
  rw [fiberAct_value]
  exact L.act_ident _ _ _

omit [H.Laws] in
theorem fiberAct_comp {U : Cᵒᵖ} {m n q : G.Section U} (g : m ⟶ n) (h : n ⟶ q) (k : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) k) :
    L.fiberAct h k (L.fiberAct g k z) = L.fiberAct (g ≫ h) k z := by
  apply (fiberEquiv H p a (atSection q) k).injective
  apply Subtype.ext
  exact (L.fiberAct_value h k (L.fiberAct g k z)).trans
    ((L.act_congr h h _ _ (L.fiberAct_value g k z) rfl).trans
      ((L.act_comp _ g h _).symm.trans (L.fiberAct_value (g ≫ h) k z).symm))

omit [H.Laws] in
theorem fiberAct_natural {U V : Cᵒᵖ} (f : U ⟶ V) {m n : G.Section U} (g : m ⟶ n) (k : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) k) :
    (family H p a).family.map (pointArrow H G.objects (ElementFamilies.along G.objects.obj f n.val) k)
      (L.fiberAct g k z) =
    L.fiberAct ((G.sectionRestriction f).map g) (k.restrict H f)
      ((family H p a).family.map (pointArrow H G.objects (ElementFamilies.along G.objects.obj f m.val) k) z) := by
  apply (fiberEquiv H p a (atSection (n.restrict G f)) (k.restrict H f)).injective
  apply Subtype.ext
  refine (fiberEquiv_restrict H p a (ElementFamilies.along G.objects.obj f n.val) k (L.fiberAct g k z)).trans ?_
  refine (congrArg ((sectionParameter J).map f.unop ≫ ·) (L.fiberAct_value g k z)).trans ?_
  refine (L.natural _ _ g _).symm.trans ?_
  refine (L.act_congr (Operations.Arrow.restrict G ((sectionParameter J).map f.unop) g)
    ((G.sectionRestriction f).map g) _
    (fiberEquiv H p a (atSection (m.restrict G f)) (k.restrict H f)
      ((family H p a).family.map (pointArrow H G.objects (ElementFamilies.along G.objects.obj f m.val) k) z)).property.1
    (fiberEquiv_restrict H p a (ElementFamilies.along G.objects.obj f m.val) k z).symm
    (Operations.SectionArrow.restrict_map G f g).symm).trans ?_
  exact (L.fiberAct_value ((G.sectionRestriction f).map g) (k.restrict H f) _).symm

theorem fiberAct_commute {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n)
    {k l : H.Section U} (h : k ⟶ l) (z : Fiber H G.objects (family H p a) (atSection m) l) :
    L.fiberAct g k (R.fiberAct (atSection m) h z) = R.fiberAct (atSection n) h (L.fiberAct g l z) := by
  apply (fiberEquiv H p a (atSection n) k).injective
  apply Subtype.ext
  refine (L.fiberAct_value g k _).trans ?_
  refine (L.act_congr g g _
    ((R.projection (fiberEquiv H p a (atSection m) l z).val h
      (fiberEquiv H p a (atSection m) l z).property.2).trans
      (fiberEquiv H p a (atSection m) l z).property.1)
    (R.fiberAct_value (atSection m) h z) rfl).trans ?_
  refine (L.commute (fiberEquiv H p a (atSection m) l z).val g h
    (fiberEquiv H p a (atSection m) l z).property.1
    (fiberEquiv H p a (atSection m) l z).property.2).trans ?_
  refine (R.act_congr h h _
    (fiberEquiv H p a (atSection n) l (L.fiberAct g l z)).property.2
    (L.fiberAct_value g l z).symm rfl).trans ?_
  exact (R.fiberAct_value (atSection n) h _).symm

def toLeftAction
    (unique : ∀ {T : Sheaf J (Type (max u v))} {m n : H.Object T}
      (e f : T ⟶ E) (he : e ≫ a = m.map) (_hf : f ≫ a = n.map),
      e ≫ p = f ≫ p → ∃! g : H.Arrow n m, R.act e g he = f)
    (cover : Presheaf.IsLocallySurjective J p.hom) : Bundle.LeftAction (R.toPrincipal unique cover) where
  act := L.fiberAct
  identity := L.fiberAct_id
  comp := L.fiberAct_comp
  natural := L.fiberAct_natural
  commute := L.fiberAct_commute
omit [H.Laws] in
/-- Evaluation uses every site stage, including nonreduced parameters. -/
theorem fiberAct_evaluate_of {T : Sheaf J (Type (max u v))} {U : Cᵒᵖ}
    (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n) (he : e ≫ p = m.map)
    (k : H.Object T) (z : T.obj.obj U)
    (w : Fiber H G.objects (family H p a) (atSection (stageObject z m)) (stageObject z k))
    (hw : w.val = e.hom.app U z) :
    (L.fiberAct (stageArrow z g) (stageObject z k) w).val = (L.act e g he).hom.app U z := by
  let r : (sectionParameter J).obj U.unop ⟶ T := sectionEquiv.symm z
  have er : (fiberEquiv H p a (atSection (stageObject z m)) (stageObject z k) w).val = r ≫ e := by
    apply sectionEquiv.injective
    change sectionEquiv (sectionEquiv.symm w.val) = sectionEquiv (r ≫ e)
    rw [sectionEquiv_comp]
    simpa only [r, Equiv.apply_symm_apply] using hw
  have gr : (stageArrow z g).map = (Operations.Arrow.restrict G r g).map := by
    apply sectionEquiv.injective
    change sectionEquiv (sectionEquiv.symm (g.map.hom.app U z)) = sectionEquiv (r ≫ g.map)
    rw [sectionEquiv_comp]
    simp only [r, Equiv.apply_symm_apply]
  have hh := (L.act_congr (stageArrow z g) (Operations.Arrow.restrict G r g)
    (fiberEquiv H p a (atSection (stageObject z m)) (stageObject z k) w).property.1
    (by change (r ≫ e) ≫ p = r ≫ m.map; rw [Category.assoc, he]) er gr).trans (L.natural r e g he)
  change sectionEquiv (L.act _ _ _) = _
  refine (congrArg sectionEquiv hh).trans ?_
  rw [sectionEquiv_comp]
  simp only [r, Equiv.apply_symm_apply]

section Maps
variable {F : Sheaf J (Type (max u v))} {q : F ⟶ G.objects} {b : F ⟶ H.objects}
  {S : Action H q b} (Q : LeftAction G H q b S)
  (k : E ⟶ F) (hp : k ≫ q = p) (ha : k ≫ b = a)

omit [H.Laws] in
theorem familyMap_equivariant
    (hk : ∀ {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
      (g : G.Arrow m n) he,
      L.act e g he ≫ k = Q.act (e ≫ k) g (by rw [Category.assoc, hp, he]))
    {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (l : H.Section U)
    (z : Fiber H G.objects (family H p a) (atSection m) l) :
    (familyMap k hp ha).app (point H G.objects (atSection n) l) (L.fiberAct g l z) =
      Q.fiberAct g l ((familyMap k hp ha).app (point H G.objects (atSection m) l) z) := by
  apply (fiberEquiv H q b (atSection n) l).injective
  apply Subtype.ext
  refine (fiberEquiv_familyMap k hp ha (atSection n) l (L.fiberAct g l z)).trans ?_
  refine (congrArg (· ≫ k) (L.fiberAct_value g l z)).trans ?_
  refine (hk _ g _).trans ?_
  refine (Q.act_congr g g _
    (fiberEquiv H q b (atSection m) l ((familyMap k hp ha).app _ z)).property.1
    (fiberEquiv_familyMap k hp ha (atSection m) l z).symm rfl).trans ?_
  exact (Q.fiberAct_value g l _).symm

omit [H.Laws] in
/-- Split-family left equivariance reflects the action on all generalized points. -/
theorem action_equivariant_of_family
    (hk : ∀ {U : Cᵒᵖ} {m n : G.Section U} (g : m ⟶ n) (l : H.Section U)
      (z : Fiber H G.objects (family H p a) (atSection m) l),
      (familyMap k hp ha).app (point H G.objects (atSection n) l) (L.fiberAct g l z) =
        Q.fiberAct g l ((familyMap k hp ha).app (point H G.objects (atSection m) l) z))
    {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ p = m.map) :
    L.act e g he ≫ k = Q.act (e ≫ k) g (by rw [Category.assoc, hp, he]) := by
  ext U z
  let l : H.Object T := ⟨e ≫ a⟩
  let w : Fiber H G.objects (family H p a) (atSection (stageObject z m)) (stageObject z l) :=
    ⟨e.hom.app U z, Prod.ext (congrArg (fun f => f.hom.app U z) he) rfl⟩
  have hh := congrArg Subtype.val (hk (stageArrow z g) (stageObject z l) w)
  change k.hom.app U (L.fiberAct (stageArrow z g) (stageObject z l) w).val =
    (Q.fiberAct (stageArrow z g) (stageObject z l) ((familyMap k hp ha).app _ w)).val at hh
  have hv := L.fiberAct_evaluate_of e g he l z w rfl
  rw [hv] at hh
  exact hh.trans (Q.fiberAct_evaluate_of (e ≫ k) g (by rw [Category.assoc, hp, he])
    l z ((familyMap k hp ha).app _ w) rfl)
end Maps
end LeftAction
end SquareKit.SheafGroupoid.Bundle.FromTotal

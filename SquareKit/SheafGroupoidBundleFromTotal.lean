import SquareKit.SheafGroupoidBundleActionTotal

/-! Conversion of actions on an actual total sheaf to the existing split family.
The family display retains both the projection and the anchor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SheafGroupoid.Bundle.FromTotal
open CategoryTheory Opposite
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (G : Operations J) [G.Laws]
  {B E : Sheaf J (Type (max u v))} (p : E ⟶ B) (a : E ⟶ G.objects)

/-- An intermediate adapter on all generalized points. Native clients derive
these operations and laws from their represented action domains. -/
structure Action where
  act {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ a = n.map) : T ⟶ E
  projection : ∀ {T} (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n) he,
    act e g he ≫ p = e ≫ p
  anchor : ∀ {T} (e : T ⟶ E) {m n : G.Object T} (g : G.Arrow m n) he,
    act e g he ≫ a = m.map
  act_id : ∀ {T} (e : T ⟶ E), act e (Operations.Arrow.ident G ⟨e ≫ a⟩) rfl = e
  act_comp : ∀ {T} (e : T ⟶ E) {m n q : G.Object T}
    (g : G.Arrow m n) (h : G.Arrow n q) he,
    act e (g.comp G h) he = act (act e h he) g (anchor e h he)
  natural : ∀ {T U} (r : U ⟶ T) (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) he,
    act (r ≫ e) (Operations.Arrow.restrict G r g)
      (by change (r ≫ e) ≫ a = r ≫ n.map; rw [Category.assoc, he]) = r ≫ act e g he

abbrev display := SheafRelation.lift p a
abbrev family := SplitSheaf.ofDisplay (display G p a)

/-- A split fiber is exactly a generalized point with the specified base and anchor. -/
def fiberEquiv (x : B.obj.Elements) (m : G.Section x.obj) :
    Fiber G B (family G p a) x m ≃
      {e : (sectionParameter J).obj x.obj.unop ⟶ E //
        e ≫ p = sectionEquiv.symm x.val ∧ e ≫ a = (m.represent G).map} where
  toFun z := ⟨sectionEquiv.symm z.val, by
    constructor
    · apply sectionEquiv.injective
      rw [sectionEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg Prod.fst z.property
    · apply sectionEquiv.injective
      rw [sectionEquiv_comp, Equiv.apply_symm_apply]
      exact (congrArg Prod.snd z.property).trans (sectionEquiv.apply_symm_apply m.val).symm⟩
  invFun e := ⟨sectionEquiv e.val, by
    apply Prod.ext
    · exact (sectionEquiv_comp e.val p).symm.trans
        ((congrArg sectionEquiv e.property.1).trans (sectionEquiv.apply_symm_apply x.val))
    · exact (sectionEquiv_comp e.val a).symm.trans
        ((congrArg sectionEquiv e.property.2).trans (sectionEquiv.apply_symm_apply m.val))⟩
  left_inv z := Subtype.ext (sectionEquiv.apply_symm_apply z.val)
  right_inv e := Subtype.ext (sectionEquiv.symm_apply_apply e.val)

omit [G.Laws] in
theorem fiberEquiv_restrict {x y : B.obj.Elements} (f : x ⟶ y)
    (m : G.Section x.obj) (z : Fiber G B (family G p a) x m) :
    (fiberEquiv G p a y (m.restrict G f.hom)
      ((family G p a).family.map (pointArrow G B f m) z)).val =
      (sectionParameter J).map f.hom.unop ≫ (fiberEquiv G p a x m z).val := by
  apply sectionEquiv.injective
  rw [sectionEquiv_naturality]
  change sectionEquiv (sectionEquiv.symm (E.obj.map f.hom z.val)) =
    E.obj.map f.hom (sectionEquiv (sectionEquiv.symm z.val))
  simp only [Equiv.apply_symm_apply]

namespace Action
variable {G p a} (R : Action G p a)

omit [G.Laws] in
private theorem object_ext {T : Sheaf J (Type (max u v))} {m n : G.Object T}
    (h : m.map = n.map) : m = n := by cases m; cases n; cases h; rfl

omit [G.Laws] in
theorem act_congr {T : Sheaf J (Type (max u v))} {e e' : T ⟶ E}
    {m n m' n' : G.Object T} (g : G.Arrow m n) (g' : G.Arrow m' n')
    (he : e ≫ a = n.map) (he' : e' ≫ a = n'.map)
    (ee : e = e') (gg : g.map = g'.map) : R.act e g he = R.act e' g' he' := by
  subst e'
  have hm : m = m' := object_ext (g.source.symm.trans ((congrArg (· ≫ G.source) gg).trans g'.source))
  have hn : n = n' := object_ext (g.target.symm.trans ((congrArg (· ≫ G.target) gg).trans g'.target))
  cases hm
  cases hn
  cases Operations.Arrow.ext G g g' gg
  rfl

omit [G.Laws] in
theorem act_ident {T : Sheaf J (Type (max u v))} (e : T ⟶ E) (m : G.Object T)
    (he : e ≫ a = m.map) : R.act e (Operations.Arrow.ident G m) he = e := by
  have hm : m = ⟨e ≫ a⟩ := object_ext he.symm
  cases hm
  exact R.act_id e

def fiberAct (x : B.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
    (z : Fiber G B (family G p a) x n) : Fiber G B (family G p a) x m :=
  (fiberEquiv G p a x m).symm ⟨R.act (fiberEquiv G p a x n z).val g
      (fiberEquiv G p a x n z).property.2,
    (R.projection _ g _).trans (fiberEquiv G p a x n z).property.1, R.anchor _ g _⟩

@[simp] theorem fiberAct_value (x : B.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
    (z : Fiber G B (family G p a) x n) :
    (fiberEquiv G p a x m (R.fiberAct x g z)).val =
      R.act (fiberEquiv G p a x n z).val g (fiberEquiv G p a x n z).property.2 := by
  simp only [fiberAct, Equiv.apply_symm_apply]

theorem fiberAct_id (x : B.obj.Elements) (m : G.Section x.obj)
    (z : Fiber G B (family G p a) x m) : R.fiberAct x (𝟙 m) z = z := by
  apply (fiberEquiv G p a x m).injective
  apply Subtype.ext
  rw [fiberAct_value]
  exact R.act_ident _ _ _

theorem fiberAct_comp (x : B.obj.Elements) {m n q : G.Section x.obj}
    (g : m ⟶ n) (h : n ⟶ q) (z : Fiber G B (family G p a) x q) :
    R.fiberAct x (g ≫ h) z = R.fiberAct x g (R.fiberAct x h z) := by
  apply (fiberEquiv G p a x m).injective
  apply Subtype.ext
  simp only [fiberAct_value]
  exact R.act_comp _ g h _

theorem fiberAct_natural {x y : B.obj.Elements} (f : x ⟶ y) {m n : G.Section x.obj}
    (g : m ⟶ n) (z : Fiber G B (family G p a) x n) :
    (family G p a).family.map (pointArrow G B f m) (R.fiberAct x g z) =
      R.fiberAct y ((G.sectionRestriction f.hom).map g)
        ((family G p a).family.map (pointArrow G B f n) z) := by
  apply (fiberEquiv G p a y (m.restrict G f.hom)).injective
  apply Subtype.ext
  rw [fiberEquiv_restrict, fiberAct_value, fiberAct_value]
  symm
  refine (R.act_congr _ (Operations.Arrow.restrict G ((sectionParameter J).map f.hom.unop) g)
    _ _ (fiberEquiv_restrict G p a f n z) ?_).trans (R.natural _ _ g _)
  exact Operations.SectionArrow.restrict_map G f.hom g

/-- The existing split-family action, with the same total sections and both indices. -/
def toAction : Bundle.Action G B where
  family := family G p a
  act := R.fiberAct
  act_id := R.fiberAct_id
  act_comp := R.fiberAct_comp
  natural := R.fiberAct_natural

theorem toAction_projection : R.toAction.projection = (SplitSheaf.displayIso (display G p a)).hom ≫ p := by
  change SplitSheaf.p (family G p a) ≫ SheafRelation.fst B G.objects = _
  rw [← SplitSheaf.displayIso_projection, Category.assoc]
  rfl

/-- Unique generalized transport and coverage give principality of the same
split family. Geometric clients prove these premises from their pairing map. -/
def toPrincipal
    (unique : ∀ {T : Sheaf J (Type (max u v))} {m n : G.Object T}
      (e f : T ⟶ E) (he : e ≫ a = m.map) (_hf : f ≫ a = n.map),
      e ≫ p = f ≫ p → ∃! g : G.Arrow n m, R.act e g he = f)
    (cover : Presheaf.IsLocallySurjective J p.hom) : Bundle.Principal G B where
  toAction := R.toAction
  principal x m n z w := by
    let e := fiberEquiv G p a x m z
    let f := fiberEquiv G p a x n w
    obtain ⟨g,hg,hu⟩ := unique e.val f.val e.property.2 f.property.2
      (e.property.1.trans f.property.1.symm)
    refine ⟨g, ?_, ?_⟩
    · apply (fiberEquiv G p a x n).injective
      apply Subtype.ext
      exact (R.fiberAct_value x g z).trans hg
    · intro h hh
      apply hu h
      exact (R.fiberAct_value x h z).symm.trans
        (congrArg (fun t => (fiberEquiv G p a x n t).val) hh)
  isLocallySurjective := by
    let := cover
    rw [R.toAction_projection]
    infer_instance
end Action

section Stages
variable {G p a} {T : Sheaf J (Type (max u v))} {U : Cᵒᵖ}

def stageObject (z : T.obj.obj U) (m : G.Object T) : G.Section U := ⟨m.map.hom.app U z⟩

def stageArrow (z : T.obj.obj U) {m n : G.Object T} (g : G.Arrow m n) :
    G.SectionArrow (stageObject z m) (stageObject z n) :=
  (G.sectionArrowEquiv _ _).symm ⟨g.map.hom.app U z,
    congrArg (fun f => f.hom.app U z) g.source, congrArg (fun f => f.hom.app U z) g.target⟩

def stageBase (e : T ⟶ E) (z : T.obj.obj U) : B.obj.Elements :=
  B.obj.elementsMk U (p.hom.app U (e.hom.app U z))

def stageFiber (e : T ⟶ E) (n : G.Object T) (he : e ≫ a = n.map) (z : T.obj.obj U) :
    Fiber G B (family G p a) (stageBase (p := p) e z) (stageObject z n) :=
  ⟨e.hom.app U z, Prod.ext rfl (congrArg (fun f => f.hom.app U z) he)⟩

/-- Generalized actions are recovered by evaluating their actual split fibers
at every site stage, rather than just at ordinary real points. -/
theorem fiberAct_evaluate_of (R : Action G p a) (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ a = n.map) (x : B.obj.Elements)
    (z : T.obj.obj x.obj) (w : Fiber G B (family G p a) x (stageObject z n))
    (hw : w.val = e.hom.app x.obj z) :
    (R.fiberAct x (stageArrow z g) w).val = (R.act e g he).hom.app x.obj z := by
  let r : (sectionParameter J).obj x.obj.unop ⟶ T := sectionEquiv.symm z
  have er : (fiberEquiv G p a x (stageObject z n) w).val = r ≫ e := by
    apply sectionEquiv.injective
    change sectionEquiv (sectionEquiv.symm w.val) = sectionEquiv (r ≫ e)
    rw [sectionEquiv_comp]
    simpa only [r, Equiv.apply_symm_apply] using hw
  have gr : (stageArrow z g).map = (Operations.Arrow.restrict G r g).map := by
    apply sectionEquiv.injective
    change sectionEquiv (sectionEquiv.symm (g.map.hom.app x.obj z)) = sectionEquiv (r ≫ g.map)
    rw [sectionEquiv_comp]
    simp only [r, Equiv.apply_symm_apply]
  have hh := (R.act_congr (stageArrow z g) (Operations.Arrow.restrict G r g)
    (fiberEquiv G p a x (stageObject z n) w).property.2 _ er gr).trans (R.natural r e g he)
  change sectionEquiv (R.act _ _ _) = _
  refine (congrArg sectionEquiv hh).trans ?_
  rw [sectionEquiv_comp]
  simp only [r, Equiv.apply_symm_apply]

theorem fiberAct_evaluate (R : Action G p a) (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ a = n.map) (z : T.obj.obj U) :
    (R.fiberAct (stageBase (p := p) e z) (stageArrow z g) (stageFiber (G := G) (p := p) (a := a) e n he z)).val =
      (R.act e g he).hom.app U z :=
  fiberAct_evaluate_of R e g he (stageBase (p := p) e z) z
    (stageFiber (G := G) (p := p) (a := a) e n he z) rfl
end Stages

section Maps
variable {G p a} {F : Sheaf J (Type (max u v))} {q : F ⟶ B} {b : F ⟶ G.objects}
  (k : E ⟶ F) (hp : k ≫ q = p) (ha : k ≫ b = a)

include hp ha in
omit [G.Laws] in
theorem map_display : k ≫ display G q b = display G p a := by
  ext U z
  exact Prod.ext (congrArg (fun f => f.hom.app U z) hp) (congrArg (fun f => f.hom.app U z) ha)

/-- A map over both indices acts on the existing actual fibers. -/
def familyMap : (family G p a).family ⟶ (family G q b).family :=
  SplitSheaf.fromOver.map (show Over.mk (display G p a) ⟶ Over.mk (display G q b) from
    Over.homMk k (map_display k hp ha))

omit [G.Laws] in
theorem fiberEquiv_familyMap (x : B.obj.Elements) (m : G.Section x.obj)
    (z : Fiber G B (family G p a) x m) :
    (fiberEquiv G q b x m ((familyMap k hp ha).app (point G B x m) z)).val =
      (fiberEquiv G p a x m z).val ≫ k := by
  apply sectionEquiv.injective
  rw [sectionEquiv_comp]
  change sectionEquiv (sectionEquiv.symm (k.hom.app x.obj z.val)) =
    k.hom.app x.obj (sectionEquiv (sectionEquiv.symm z.val))
  simp only [Equiv.apply_symm_apply]

omit [G.Laws] in
theorem familyMap_total : SplitSheaf.totalMap (familyMap k hp ha) ≫
    (SplitSheaf.displayIso (display G q b)).hom =
      (SplitSheaf.displayIso (display G p a)).hom ≫ k := rfl

omit [G.Laws] in
theorem familyMap_id : familyMap (G := G) (𝟙 E) (Category.id_comp p) (Category.id_comp a) =
    𝟙 (family G p a).family := rfl

omit [G.Laws] in
theorem familyMap_comp {H : Sheaf J (Type (max u v))} {r : H ⟶ B} {c : H ⟶ G.objects}
    (l : F ⟶ H) (hq : l ≫ r = q) (hb : l ≫ c = b) :
    familyMap (k ≫ l) (by rw [Category.assoc, hq, hp]) (by rw [Category.assoc, hb, ha]) =
      familyMap k hp ha ≫ familyMap l hq hb := rfl

theorem familyMap_equivariant (R : Action G p a) (Q : Action G q b)
    (hk : ∀ {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
      (g : G.Arrow m n) he,
      R.act e g he ≫ k = Q.act (e ≫ k) g (by rw [Category.assoc, ha, he]))
    (x : B.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
    (z : Fiber G B (family G p a) x n) :
    (familyMap k hp ha).app (point G B x m) (R.fiberAct x g z) =
      Q.fiberAct x g ((familyMap k hp ha).app (point G B x n) z) := by
  apply (fiberEquiv G q b x m).injective
  apply Subtype.ext
  rw [fiberEquiv_familyMap, Action.fiberAct_value, Action.fiberAct_value]
  refine (hk _ g _).trans ?_
  exact Q.act_congr g g _ _ (fiberEquiv_familyMap k hp ha x n z).symm rfl

/-- Equivariance of split fibers reflects equivariance over every sheaf parameter. -/
theorem action_equivariant_of_family (R : Action G p a) (Q : Action G q b)
    (hk : ∀ (x : B.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
      (z : Fiber G B (family G p a) x n),
      (familyMap k hp ha).app (point G B x m) (R.fiberAct x g z) =
        Q.fiberAct x g ((familyMap k hp ha).app (point G B x n) z))
    {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ a = n.map) :
    R.act e g he ≫ k = Q.act (e ≫ k) g (by rw [Category.assoc, ha, he]) := by
  ext U z
  let x := stageBase (p := p) e z
  let w := stageFiber (G := G) (p := p) (a := a) e n he z
  have hh := congrArg Subtype.val (hk x (stageArrow z g) w)
  change k.hom.app U (R.fiberAct x (stageArrow z g) w).val =
    (Q.fiberAct x (stageArrow z g) ((familyMap k hp ha).app _ w)).val at hh
  have hv : (R.fiberAct x (stageArrow z g) w).val = (R.act e g he).hom.app U z :=
    fiberAct_evaluate R e g he z
  rw [hv] at hh
  exact hh.trans (fiberAct_evaluate_of Q (e ≫ k) g (by rw [Category.assoc, ha, he])
    x z ((familyMap k hp ha).app _ w) rfl)
end Maps

section Recovery
variable {G p a} {F : Sheaf J (Type (max u v))} {q : F ⟶ B} {b : F ⟶ G.objects}
  (k : (family G p a).family ⟶ (family G q b).family)

/-- Recover the map of actual total sheaves, keeping both display indices. -/
def recoveredHom : E ⟶ F := (SplitSheaf.displayIso (display G p a)).inv ≫
  SplitSheaf.totalMap k ≫ (SplitSheaf.displayIso (display G q b)).hom

omit [G.Laws] in
theorem recoveredHom_display : recoveredHom k ≫ display G q b = display G p a := by
  rw [recoveredHom, Category.assoc, Category.assoc, SplitSheaf.displayIso_projection,
    SplitSheaf.totalMap_projection]
  rw [← SplitSheaf.displayIso_projection]
  simp

omit [G.Laws] in
theorem recoveredHom_projection : recoveredHom k ≫ q = p := by
  have h := congrArg (fun z => z ≫ SheafRelation.fst B G.objects) (recoveredHom_display k)
  rw [Category.assoc] at h
  exact h

omit [G.Laws] in
theorem recoveredHom_anchor : recoveredHom k ≫ b = a := by
  have h := congrArg (fun z => z ≫ SheafRelation.snd B G.objects) (recoveredHom_display k)
  rw [Category.assoc] at h
  exact h

omit [G.Laws] in
theorem familyMap_recoveredHom :
    familyMap (recoveredHom k) (recoveredHom_projection k) (recoveredHom_anchor k) = k := by
  apply SplitSheaf.totalMap_injective
  apply (cancel_mono (SplitSheaf.displayIso (display G q b)).hom).mp
  rw [familyMap_total, recoveredHom]
  simp

omit [G.Laws] in
theorem recoveredHom_familyMap (f : E ⟶ F) (hp : f ≫ q = p) (ha : f ≫ b = a) :
    recoveredHom (familyMap f hp ha) = f := by
  rw [recoveredHom, familyMap_total]
  simp

theorem recoveredHom_equivariant (R : Action G p a) (Q : Action G q b)
    (hk : ∀ (x : B.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
      (z : Fiber G B (family G p a) x n),
      k.app (point G B x m) (R.fiberAct x g z) = Q.fiberAct x g (k.app (point G B x n) z))
    {T : Sheaf J (Type (max u v))} (e : T ⟶ E) {m n : G.Object T}
    (g : G.Arrow m n) (he : e ≫ a = n.map) :
    R.act e g he ≫ recoveredHom k =
      Q.act (e ≫ recoveredHom k) g (by rw [Category.assoc, recoveredHom_anchor, he]) := by
  apply action_equivariant_of_family (recoveredHom k) (recoveredHom_projection k)
    (recoveredHom_anchor k) R Q
  intro x m n g z
  rw [familyMap_recoveredHom]
  exact hk x g z
end Recovery

end SquareKit.SheafGroupoid.Bundle.FromTotal

namespace SquareKit.SheafGroupoid.Bundle
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Operations J} [G.Laws] {X : Sheaf J (Type (max u v))}
  {P Q : Principal G X} (k : P.family.family ⟶ Q.family.family)

/-- A family map retains the actual action arrow and maps its bundle point. -/
def familyActionDomainMap : total (ActionDomain P) ⟶ total (ActionDomain Q) :=
  ⟨{ app U := ↾fun z => ⟨((SplitSheaf.totalMap k).hom.app U z.1.1,z.1.2),⟨z.2.val,z.2.property⟩⟩
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro z
       apply Sigma.ext
       · apply Prod.ext
         · exact NatTrans.naturality_apply (SplitSheaf.totalMap k).hom f z.1.1
         · rfl
       · rfl }⟩

/-- The actual total-action square detects equivariance at every site stage. -/
theorem equivariant_of_actionTotal
    (h : actionTotal P ≫ SplitSheaf.totalMap k = familyActionDomainMap k ≫ actionTotal Q)
    (x : X.obj.Elements) {m n : G.Section x.obj} (g : m ⟶ n)
    (p : Fiber G X P.family x n) :
    k.app (point G X x m) (P.act x g p) = Q.act x g (k.app (point G X x n) p) := by
  let z : (total P).obj.Elements := (total P).obj.elementsMk x.obj ⟨(x.val,n.val),p⟩
  let r := (regularFiberEquiv G (localObject P) z m).symm g
  let zq : (total Q).obj.Elements := (total Q).obj.elementsMk x.obj
    ⟨(x.val,n.val),k.app (point G X x n) p⟩
  let rq : Fiber G (total Q) (regularFamily G (localObject Q)) zq m := ⟨r.val,r.property⟩
  have hq : regularFiberEquiv G (localObject Q) zq m rq = g := by
    apply Operations.Arrow.ext
    change sectionEquiv.symm (sectionEquiv g.map) = g.map
    exact Equiv.symm_apply_apply _ _
  have he := congrArg (fun f : total (ActionDomain P) ⟶ total Q =>
    f.hom.app x.obj ⟨(z.val,m.val),r⟩) h
  change (⟨(x.val,m.val), k.app (point G X x m)
    (P.act x (regularFiberEquiv G (localObject P) z m r) p)⟩ : (total Q).obj.obj x.obj) =
    ⟨(x.val,m.val),Q.act x (regularFiberEquiv G (localObject Q) zq m rq)
      (k.app (point G X x n) p)⟩ at he
  have hr : regularFiberEquiv G (localObject P) z m r = g := Equiv.apply_symm_apply _ _
  rw [hr, hq] at he
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

end SquareKit.SheafGroupoid.Bundle

namespace SquareKit.SheafGroupoid.Bundle.FromTotal.Action
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Operations J} [G.Laws] {B E : Sheaf J (Type (max u v))}
  {p : E ⟶ B} {a : E ⟶ G.objects} (R : FromTotal.Action G p a)
  (unique : ∀ {T : Sheaf J (Type (max u v))} {m n : G.Object T}
    (e f : T ⟶ E) (he : e ≫ a = m.map) (_hf : f ≫ a = n.map),
    e ≫ p = f ≫ p → ∃! g : G.Arrow n m, R.act e g he = f)
  (cover : Presheaf.IsLocallySurjective J p.hom)
  {T : Sheaf J (Type (max u v))} (e : T ⟶ E)
  {m n : G.Object T} (g : G.Arrow m n) (he : e ≫ a = n.map)

include he in
theorem actionInput_compatible :
    (e ≫ (SplitSheaf.displayIso (display G p a)).inv) ≫
      (Bundle.localObject (R.toPrincipal unique cover)).map = g.map ≫ G.target := by
  change (e ≫ (SplitSheaf.displayIso (display G p a)).inv) ≫
    (SplitSheaf.p (family G p a) ≫ SheafRelation.snd B G.objects) = _
  rw [Category.assoc, ← SplitSheaf.displayIso_projection]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change e ≫ a = _
  exact he.trans g.target.symm

def actionInput : T ⟶ Bundle.total (Bundle.ActionDomain (R.toPrincipal unique cover)) :=
  Bundle.regularLift G (Bundle.localObject (R.toPrincipal unique cover))
    (e ≫ (SplitSheaf.displayIso (display G p a)).inv) g.map (R.actionInput_compatible unique cover e g he)

theorem actionInput_total : R.actionInput unique cover e g he ≫
    Bundle.actionTotal (R.toPrincipal unique cover) ≫
      (SplitSheaf.displayIso (display G p a)).hom = R.act e g he := by
  let g0 : G.Arrow (⟨g.map ≫ G.source⟩ : G.Object T) ⟨e ≫ a⟩ :=
    ⟨g.map,rfl,g.target.trans he.symm⟩
  have hg : R.act e g0 rfl = R.act e g he := R.act_congr g0 g rfl he rfl rfl
  rw [← hg]
  ext U z
  change (R.fiberAct (stageBase (p := p) e z) (stageArrow z g0)
    (stageFiber (G := G) (p := p) (a := a) e (⟨e ≫ a⟩ : G.Object T) rfl z)).val = _
  exact fiberAct_evaluate R e g0 rfl z

end SquareKit.SheafGroupoid.Bundle.FromTotal.Action

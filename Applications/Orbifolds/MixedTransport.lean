import Applications.AD.MixedEvaluation
import SquareKit.SmoothConstantAction
import SquareKit.SmoothOpenScalar
import SquareKit.SheafActionQuotientDescent

/-! Equivariant mixed transport on four coefficient tuples. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.MixedTransport
open CategoryTheory SquareKit SmoothAlgebra SmoothConstantAction SmoothOpenSite
open Applications.AD MixedEvaluation
attribute [local instance] DualExtension.smoothStructure
variable {G : Type} [Group G] {n : ℕ}

/-- A strict action by smooth maps of the coordinate space. -/
structure Action (G : Type) [Group G] (n : ℕ) where
  coord : G → Fin n → Operation n
  one : ∀ i, coord 1 i = SmoothAlgebra.projection i
  mul : ∀ g h i, coord (g*h) i = substitute (coord g i) (coord h)

abbrev Data (A : Type) (n : ℕ) :=
  ((Fin n → A) × (Fin n → A)) × ((Fin n → A) × (Fin n → A))

variable {A B : Type} [CommRing A] [Algebra ℝ A] [Structure A]
  [CommRing B] [Algebra ℝ B] [Structure B]

def packData : Data A n ≃ (Fin n → DualNumber (DualNumber A)) where
  toFun z i := ⟨⟨z.1.1 i,z.1.2 i⟩,⟨z.2.1 i,z.2.2 i⟩⟩
  invFun z := ((fun i => (z i).fst.fst,fun i => (z i).fst.snd),
    (fun i => (z i).snd.fst,fun i => (z i).snd.snd))
  left_inv _ := rfl
  right_inv _ := rfl

def dual (k : Hom A B) : Hom (DualNumber A) (DualNumber B) where
  toFun z := ⟨k z.fst,k z.snd⟩
  map_act f z := by
    apply TrivSqZeroExt.ext
    · exact k.map_act _ _
    · change k.toAlgHom (∑ i, act (derivative f i) (fun j => (z j).fst) * (z i).snd) =
        ∑ i, act (derivative f i) (fun j => k (z j).fst) * k (z i).snd
      simp only [map_sum,map_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t => t * k (z i).snd) (k.map_act _ _)

namespace Action
variable (a : Action G n)

def move (g : G) (z : Data A n) : Data A n :=
  packData.symm (fun i => @act (DualNumber (DualNumber A)) inferInstance inferInstance inferInstance n (a.coord g i) (packData z))

theorem move_one (z : Data A n) : a.move 1 z = z := by
  simp only [move,a.one,Structure.projection,Equiv.symm_apply_apply]

theorem move_mul (g h : G) (z : Data A n) :
    a.move (g*h) z = a.move g (a.move h z) := by
  simp only [move,a.mul,Structure.substitute,Equiv.apply_symm_apply]

theorem real (g : G) (z : Data ℝ n) (i : Fin n) :
    (((a.move g z).1.1 i,(a.move g z).1.2 i),((a.move g z).2.1 i,(a.move g z).2.2 i)) =
      SecondOrder.twice (a.coord g i).val (a.coord g i).property z := by
  obtain ⟨⟨x,u⟩,v,w⟩ := z
  rw [← MixedEvaluation.tangent,MixedEvaluation.evaluation]
  rfl

theorem base (g : G) (z : Data A n) (i : Fin n) :
    (a.move g z).1.1 i = act (a.coord g i) z.1.1 := rfl

theorem axes (g : G) (z : Data A n) (i : Fin n) :
    ((a.move g z).1.2 i,(a.move g z).2.1 i) =
      (differential (a.coord g i) z.1.1 z.1.2,differential (a.coord g i) z.1.1 z.2.1) := by
  apply Prod.ext
  · rfl
  · change TrivSqZeroExt.fst (∑ j, act (derivative (a.coord g i) j)
      (fun k => (packData z k).fst) * (packData z j).snd) = _
    rw [TrivSqZeroExt.fst_sum]
    rfl

abbrev space (n : ℕ) :=
  let P := SheafRelation.product (scalarPower n) (scalarPower n)
  SheafRelation.product P P

private theorem natural (k : Hom A B) (g : G) (z : Data A n) (i : Fin n) :
    packData (a.move g ((k ∘ z.1.1,k ∘ z.1.2),(k ∘ z.2.1,k ∘ z.2.2))) i =
      dual (dual k) (packData (a.move g z) i) :=
  ((dual (dual k)).map_act (a.coord g i) (packData z)).symm

def transport (g : G) : space n ⟶ space n :=
  ⟨{app X := ↾fun z => a.move (A := SmoothPresentationSite.Carrier X.unop.unop) g z
    naturality X Y k := by
      apply ConcreteCategory.hom_ext
      intro z
      apply (packData (A := SmoothPresentationSite.Carrier Y.unop.unop) (n := n)).injective
      funext i
      exact a.natural (SmoothPresentationSite.smoothMap k.unop.unop) g z i}⟩

def representation : Representation G (space n) where
  map := a.transport
  one := by
    ext X z
    exact a.move_one (A := SmoothPresentationSite.Carrier X.unop.unop) z
  mul g h := by
    ext X z
    exact a.move_mul (A := SmoothPresentationSite.Carrier X.unop.unop) g h z

open SheafActionQuotient
variable {X : Sheaf SmoothOpenSite.topology Type}

/-- For two global representatives, compatible changes on a locally
surjective split display glue to precisely the labels relating them. -/
def changes (D : SplitSheaf.Ty X)
    [Presheaf.IsLocallySurjective SmoothOpenSite.topology (SplitSheaf.p D).hom]
    (x y : X ⟶ space n) :
    Descent.Map (Descent.canonicalDatum D (chart a.representation.action x))
      (Descent.canonicalDatum D (chart a.representation.action y)) ≃
    {g : X ⟶ SheafTorsor.groupSheaf (locallyConstantGroup G) //
      a.representation.action.onMap g y = x} :=
  (Descent.canonicalArrowEquiv D _ _).trans (chartArrowEquiv x y)

open SheafRelation (product fst snd lift)

abbrev axis (n : ℕ) := product (scalarPower n) (scalarPower n)
abbrev pair (n : ℕ) := product (axis n) (scalarPower n)

def left : pair n ⟶ axis n := fst _ _
def right : pair n ⟶ axis n := lift (left ≫ fst _ _) (snd _ _)
def forget : space n ⟶ pair n := lift (fst _ _) (snd _ _ ≫ fst _ _)

private theorem separate {l r : X ⟶ pair n} (h : l ≫ left = r ≫ left)
    (k : l ≫ right = r ≫ right) : l = r := by
  ext U z
  exact Prod.ext (congrArg (fun t : X ⟶ axis n => t.hom.app U z) h)
    (congrArg (fun t : X ⟶ axis n => (t.hom.app U z).2) k)

theorem square (n : ℕ) :
    IsPullback (left (n := n)) right (fst _ _) (fst _ _) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rfl
  · intro X l r h k
    exact separate h k
  · intro X l r h
    refine ⟨lift l (r ≫ snd _ _),rfl,?_⟩
    ext U z
    exact Prod.ext (congrArg (fun t : X ⟶ scalarPower n => t.hom.app U z) h) rfl

private def repeatAxis : axis n ⟶ space n := lift (𝟙 _) (𝟙 _)
private def repeatLast : pair n ⟶ space n :=
  lift left (lift (snd _ _) (snd _ _))

def single (g : G) : axis n ⟶ axis n := repeatAxis ≫ a.transport g ≫ fst _ _
def both (g : G) : pair n ⟶ pair n := repeatLast ≫ a.transport g ≫ forget

theorem single_first (g : G) :
    a.transport g ≫ fst _ _ = fst _ _ ≫ a.single g := rfl

theorem forget_both (g : G) :
    a.transport g ≫ forget = forget ≫ a.both g := by
  ext U z
  refine Prod.ext rfl ?_
  funext i
  let A := SmoothPresentationSite.Carrier U.unop.unop
  exact (congrArg Prod.snd (a.axes (A := A) g z i)).trans
    (congrArg Prod.snd (a.axes (A := A) g (z.1,z.2.1,z.2.1) i)).symm

private def descend {P Q : Sheaf SmoothOpenSite.topology Type} (p : Representation G P)
    (k : P ⟶ Q) (i : Q ⟶ P) (hi : i ≫ k = 𝟙 _)
    (m : G → (Q ⟶ Q)) (h : ∀ g, p.map g ≫ k = k ≫ m g) :
    Representation G Q where
  map := m
  one := by
    have e := congrArg (fun t => i ≫ t) (h 1)
    rwa [p.one,Category.id_comp,← Category.assoc,hi,Category.id_comp,eq_comm] at e
  mul g l := by
    have e := congrArg (fun t => i ≫ t) (h (g*l))
    rwa [p.mul,Category.assoc,h,← Category.assoc (p.map l),h,Category.assoc k,← Category.assoc,hi,Category.id_comp,
      ← Category.assoc,hi,Category.id_comp,eq_comm] at e

def singleAction : Representation G (axis n) :=
  descend a.representation (fst _ _) repeatAxis rfl a.single a.single_first

def pairAction : Representation G (pair n) :=
  descend a.representation forget repeatLast rfl a.both a.forget_both

theorem both_left (g : G) :
    a.both g ≫ left = left ≫ a.single g := rfl

theorem both_right (g : G) :
    a.both g ≫ right = right ≫ a.single g := by
  ext U z
  refine Prod.ext rfl ?_
  funext i
  exact congrArg Prod.snd (a.axes (A := SmoothPresentationSite.Carrier U.unop.unop)
    g (z.1,z.2,z.2) i)

private theorem localMap {P Q : Sheaf SmoothOpenSite.topology Type}
    (p : Representation G P) (q : Representation G Q) (k : P ⟶ Q)
    (h : ∀ g, p.map g ≫ k = k ≫ q.map g)
    (l : X ⟶ SheafTorsor.groupSheaf (locallyConstantGroup G)) (x : X ⟶ P) :
    p.action.onMap l x ≫ k = q.action.onMap l (x ≫ k) := by
  ext U z
  let g := l.hom.app U z
  let w := x.hom.app U z
  change k.hom.app U (p.act U g w) = q.act U g (k.hom.app U w)
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp Q.property) _
    (Presheaf.imageSieve_mem SmoothOpenSite.topology (constantLabel G) g)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨d,hd⟩ := hf
  erw [← NatTrans.naturality_apply, p.act_natural,q.act_natural,← hd,
    p.act_constant,q.act_constant,← NatTrans.naturality_apply k.hom]
  exact congrArg (fun t : P ⟶ Q => t.hom.app _ (P.obj.map f.op w)) (h d)

theorem restrict_label
    (l : X ⟶ SheafTorsor.groupSheaf (locallyConstantGroup G)) (x : X ⟶ space n) :
    a.representation.action.onMap l x ≫ forget = a.pairAction.action.onMap l (x ≫ forget) :=
  localMap a.representation a.pairAction forget a.forget_both l x

/-- Both components must use the same label, including its ineffective part. -/
def compatible (x y : X ⟶ pair n) :
    Arrow (chart a.pairAction.action x) (chart a.pairAction.action y) ≃
    {l : X ⟶ SheafTorsor.groupSheaf (locallyConstantGroup G) //
      a.singleAction.action.onMap l (y ≫ left) = x ≫ left ∧
      a.singleAction.action.onMap l (y ≫ right) = x ≫ right} := by
  refine (chartArrowEquiv x y).trans (Equiv.subtypeEquivRight fun l => ?_)
  rw [← localMap a.pairAction a.singleAction left a.both_left,
      ← localMap a.pairAction a.singleAction right a.both_right]
  exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => separate h.1 h.2⟩

/-- Glue a change of representatives, then restrict its two endpoints to
the axes. The resulting arrow still carries the original glued label. -/
def restrictChange (D : SplitSheaf.Ty X)
    [Presheaf.IsLocallySurjective SmoothOpenSite.topology (SplitSheaf.p D).hom]
    (x y : X ⟶ space n)
    (d : Descent.Map (Descent.canonicalDatum D (chart a.representation.action x))
      (Descent.canonicalDatum D (chart a.representation.action y))) :
    Arrow (chart a.pairAction.action (x ≫ forget)) (chart a.pairAction.action (y ≫ forget)) :=
  let l := a.changes D x y d
  chartArrowOfRelation l.val _ _ ((a.restrict_label l.val y).symm.trans
    (congrArg (fun t => t ≫ forget) l.property))

theorem restrictChange_label (D : SplitSheaf.Ty X)
    [Presheaf.IsLocallySurjective SmoothOpenSite.topology (SplitSheaf.p D).hom]
    (x y : X ⟶ space n)
    (d : Descent.Map (Descent.canonicalDatum D (chart a.representation.action x))
      (Descent.canonicalDatum D (chart a.representation.action y))) :
    (a.compatible _ _ (a.restrictChange D x y d)).val = (a.changes D x y d).val := by
  let l := a.changes D x y d
  let r : {g : X ⟶ SheafTorsor.groupSheaf (locallyConstantGroup G) //
      a.pairAction.action.onMap g (y ≫ forget) = x ≫ forget} :=
    ⟨l.val,(a.restrict_label l.val y).symm.trans (congrArg (fun t => t ≫ forget) l.property)⟩
  exact congrArg Subtype.val ((chartArrowEquiv (a := a.pairAction.action) _ _).apply_symm_apply r)

end Action
end Orbifolds.MixedTransport

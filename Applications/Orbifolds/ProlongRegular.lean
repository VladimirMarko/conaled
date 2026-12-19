import Applications.Orbifolds.ProlongAction

/-! Recognition on regular objects and extension by the thick descent universal property. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
local notation "J" => SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh} (B : Bibundle G K)
open ThickBundles BalancedProduct BalancedFactorization Bibundle
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open ThickDescent

theorem recovers (f : X ⟶ T Y) : generic X ≫ ProlongTensor.map (evaluate f) = f := by
  apply evaluateEquiv.injective
  change evaluate _ = evaluate _
  rw [evaluate_map,show evaluate (generic X) = 𝟙 _ from evaluateEquiv.apply_symm_apply _,Category.id_comp]

def induced (m : G.Object X) : (prolonged G).Object (T X) := ⟨ProlongTensor.map m.map⟩

theorem rebase (r : Y ⟶ X) :
    Bundle.restriction r ⋙ bundles G Y =
    bundles G X ⋙ Bundle.restriction (ProlongTensor.map r) := rfl

theorem base_equal (r : Y ⟶ X) :
    Bundle.restriction (expand r) ⋙ realize G Y =
      realize G X ⋙ Bundle.restriction r := by
  unfold realize
  rw [← Functor.assoc,rebase,Functor.assoc,Functor.assoc,restriction_comp,restriction_comp,
    generic_natural]

theorem fiber_arrow (m : G.Object X) (x : (T X).obj.Elements)
    (n : (prolonged G).Section x.obj)
    (p : Fiber _ _ (regularFamily (prolonged G) (induced m)) x n) :
    arrows n (value (prolonged G) (induced m) x)
      (regularFiberEquiv (prolonged G) (induced m) x n p) =
    regularFiberEquiv G m ((liftElements X).obj x) (up n) p := by
  apply Operations.Arrow.ext
  rw [read_arrow,regularFiberEquiv_map,regularFiberEquiv_map]
  unfold lower
  exact congrArg (sectionEquiv (U := D x.obj) (F := G.arrows)).symm ((sectionEquiv (U := x.obj) (F := T G.arrows)).apply_symm_apply p.val)

theorem act_value (m : G.Object X) (x : X.obj.Elements)
    (n k : G.Section x.obj) (g : n ⟶ k) (p : Fiber G X (regularFamily G m) x k) :
    regularFiberEquiv G m x n ((regular G m).act x g p) =
      g ≫ regularFiberEquiv G m x k p := Equiv.apply_symm_apply _ _

def regularComparison (m : G.Object X) :
    regular (prolonged G) (induced m) ⟶ principal (regular G m) where
  hom := 𝟙 _
  equivariant x n k g p := by
    apply (regularFiberEquiv G m ((liftElements X).obj x) (up n)).injective
    exact (fiber_arrow m x n ((regular (prolonged G) (induced m)).act x g p)).symm.trans (by
      rw [act_value,mult,fiber_arrow]
      exact (act_value m ((liftElements X).obj x) (up n) (up k) (arrows n k g) p).symm)

open CategoryTheory.Bicategory
attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso Strict.associator_eqToIso
/-- Use the equalities of an ordinary natural transformation as its
pseudonaturality isomorphisms in a strict target. -/
def promote {I : Type*} [Category I] {W : Type*} [Bicategory W] [Strict W] {F H : I ⥤ W} (e : F ⟶ H) :
    F.toPseudofunctor' ⟶ H.toPseudofunctor' where
  app X := e.app X.as
  naturality f := eqToIso (e.naturality f.as)
  naturality_naturality := by
    intro X Y f g h
    obtain rfl := LocallyDiscrete.eq_of_hom h
    have hh : h = 𝟙 f := Subsingleton.elim _ _
    subst h
    simp only [PrelaxFunctor.map₂_id]
    simp
  naturality_id X := by simp
  naturality_comp f g := by simp

def asNatural (G : Op) [G.Laws] :
    thickening.op ⋙ Bundle.functor G ⟶ Bundle.functor (prolonged G) where
  app X := (realize G X.unop).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (base_equal f.unop)

def direct (G : Op) [G.Laws] : ThickBundles.bundles G ⟶ thin G :=
  promote (asNatural G)

theorem principal_eq {P Q : Principal G X} (f : P ⟶ Q)
    (h : P.family = Q.family) (hf : f.hom = eqToHom (congrArg SplitSheaf.Ty.family h)) :
    P = Q := by
  rcases P with ⟨⟨u,a,_,_,_⟩,_,_⟩
  rcases Q with ⟨⟨v,b,_,_,_⟩,_,_⟩
  change u = v at h
  subst v
  have e := f.equivariant
  rw [hf] at e
  have ab : a = b := by
    funext x n k g p
    exact e x g p
  subst b
  rfl

theorem reg_eq (m : G.Object X) : regular (prolonged G) (induced m) =
    principal (regular G m) := principal_eq (regularComparison m) rfl rfl

theorem recovers_obj (m : (prolonged G).Object X) :
    ((realize G X).obj (regular G (obj G m))) = regular (prolonged G) m := by
  change reindex (principal (regular G (obj G m))) (generic X) = _
  rw [← reg_eq, regular_reindex]
  exact congrArg (regular (prolonged G)) (congrArg Operations.Object.mk (recovers m.map))
end Orbifolds.ProlongAction
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh}
open ThickBundles BalancedProduct BalancedFactorization Bibundle ThickDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

def inducedArrow {m n : G.Object X} (f : m ⟶ n) : induced m ⟶ induced n where
  map := ProlongTensor.map f.map
  source := congrArg ProlongTensor.map f.source
  target := congrArg ProlongTensor.map f.target

theorem arrow_value {m n : G.Object X} (f : m ⟶ n) (x : (T X).obj.Elements) :
    arrows _ _ (arrowValue (prolonged G) (inducedArrow f) x) =
      arrowValue G f ((liftElements X).obj x) := by
  apply Operations.Arrow.ext
  rw [read_arrow,arrowValue_map,arrowValue_map]
  change lower (_ ≫ ProlongTensor.map f.map) = _
  rw [lower_map]
  exact congrArg (fun z => (sectionEquiv (U := D x.obj) (F := X)).symm z ≫ f.map)
    ((sectionEquiv (U := x.obj) (F := T X)).apply_symm_apply x.val)

theorem regular_natural {m n : G.Object X} (f : m ⟶ n) :
    regularMap (prolonged G) (inducedArrow f) ≫ regularComparison n =
      regularComparison m ≫ onMap (regularMap G f) := by
  apply Bundle.Map.ext
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro p
  let x := (T X).obj.elementsMk z.obj z.val.1
  let a : (prolonged G).Section z.obj := ⟨z.val.2⟩
  apply (regularFiberEquiv G n ((liftElements X).obj x) (up a)).injective
  exact (fiber_arrow n x a (regularMapValue (prolonged G) (inducedArrow f) x a p)).symm.trans (by
    unfold regularMapValue
    rw [Equiv.apply_symm_apply,mult]
    exact (congrArg₂ (fun u v => u ≫ v) (fiber_arrow m x a p) (arrow_value f x)).trans
      ((Equiv.apply_symm_apply (regularFiberEquiv G n ((liftElements X).obj x) (up a))
        (regularFiberEquiv G m ((liftElements X).obj x) (up a) p ≫ arrowValue G f ((liftElements X).obj x))).symm))

theorem reindex_regular {m n : G.Object X} (f : m ⟶ n) (r : Y ⟶ X) :
    (Bundle.restriction r).map (regularMap G f) = regularMap G (f.restrict G r) := rfl

theorem reg_cast {P Q : Principal G X} (h : P = Q) (f : P ⟶ Q)
    (hf : f.hom = eqToHom (congrArg (fun V : Principal G X => V.family.family) h)) :
    f = eqToHom h := by
  subst Q
  exact Bundle.Map.ext _ _ hf

theorem equal_reg (m : G.Object X) : regularComparison m = eqToHom (reg_eq m) :=
  reg_cast _ _ rfl

theorem restrict_eq {m n s t : G.Object X} (f : m ⟶ n) (g : s ⟶ t) (e : f.map = g.map)
    (a : regular G m = regular G s) (b : regular G n = regular G t) :
    regularMap G f ≫ eqToHom b = eqToHom a ≫ regularMap G g := by
  have hs : m = s := congrArg Operations.Object.mk
    (f.source.symm.trans ((congrArg (· ≫ G.source) e).trans g.source))
  have ht : n = t := congrArg Operations.Object.mk
    (f.target.symm.trans ((congrArg (· ≫ G.target) e).trans g.target))
  subst s t
  have : f = g := Operations.Arrow.ext G _ _ e
  subst g
  simp

theorem recover_square {W : Type*} [Category W] {A B C D E F : W}
    {f : A ⟶ B} {g : C ⟶ D} {h : E ⟶ F}
    {ac : A = C} {bd : B = D} {ae : A = E} {bf : B = F}
    (u : f ≫ eqToHom bd = eqToHom ac ≫ g)
    (v : f ≫ eqToHom bf = eqToHom ae ≫ h) (ce : C = E) (df : D = F) :
    g ≫ eqToHom df = eqToHom ce ≫ h := by
  subst C D E F
  simp_all

theorem regular_change {m n : G.Object X} (f : m ⟶ n) (r : Y ⟶ T X)
    {s t : (prolonged G).Object Y} (g : s ⟶ t)
    (h : r ≫ ProlongTensor.map f.map = g.map)
    (a : reindex (principal (regular G m)) r = regular (prolonged G) s)
    (b : reindex (principal (regular G n)) r = regular (prolonged G) t) :
    (Bundle.restriction r).map (onMap (regularMap G f)) ≫ eqToHom b =
      eqToHom a ≫ regularMap (prolonged G) g := by
  have e := regular_natural f
  rw [equal_reg,equal_reg] at e
  have u := congrArg (Bundle.restriction r).map e
  rw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map,reindex_regular] at u
  let ac := congrArg (Bundle.restriction r (G := prolonged G)).obj (reg_eq m)
  let bd := congrArg (Bundle.restriction r (G := prolonged G)).obj (reg_eq n)
  have v := restrict_eq ((inducedArrow f).restrict _ r) g h (ac.trans a) (bd.trans b)
  exact recover_square u v a b

theorem recovering_map {m n : (prolonged G).Object X} (f : m ⟶ n) :
    (realize G X).map (regularMap G (arrow f)) ≫ eqToHom (recovers_obj n) =
      eqToHom (recovers_obj m) ≫ regularMap (prolonged G) f := by
  exact regular_change (arrow f) (generic X) f (recovers f.map) (recovers_obj m) (recovers_obj n)

theorem regular_functor (G : Op) [G.Laws] (X : Sh) :
    evaluation G X ⋙ regularFunctor G ⋙ realize G X = regularFunctor (prolonged G) :=
  CategoryTheory.Functor.ext recovers_obj (by
    intro m n f
    have e := recovering_map f
    exact (cancel_mono (eqToHom (recovers_obj n))).mp (by
      rw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
      exact e))
end Orbifolds.ProlongAction
end

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
variable {G K : Op} [G.Laws] [K.Laws] {X Y : Sh}
open ThickBundles BalancedProduct BalancedFactorization Bibundle ThickDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Bicategory
section
variable {I : Type*} [Bicategory I] {W : Type*} [Bicategory W] [Strict W]
    {A B C : Pseudofunctor I W}

/-- Each specified naturality cell is transport along an equality of 1-cells.
Equality of their endpoints alone would allow other automorphisms. -/
def Rigid (F : A ⟶ B) : Prop :=
  ∀ {X Y : I} (f : X ⟶ Y), ∃ e : A.map f ≫ F.app Y = F.app X ≫ B.map f,
    (F.naturality f).hom = eqToHom e

attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso Strict.associator_eqToIso

theorem rigid_comp {F : A ⟶ B} {H : B ⟶ C} (u : Rigid F) (v : Rigid H) : Rigid (F ≫ H) := by
  intro X Y f
  obtain ⟨p,hp⟩ := u f
  obtain ⟨q,hq⟩ := v f
  refine ⟨show A.map f ≫ F.app Y ≫ H.app Y = (F.app X ≫ H.app X) ≫ C.map f by
    rw [← Category.assoc,p,Category.assoc,q,Category.assoc],?_⟩
  simp [hp,hq]

def rigidIso {F H : A ⟶ B} (u : Rigid F) (v : Rigid H) (e : ∀ x, F.app x = H.app x) :
    F ≅ H :=
  Pseudofunctor.StrongTrans.isoMk (fun x => eqToIso (e x)) (by
    intro X Y f
    obtain ⟨p,hp⟩ := u f
    obtain ⟨q,hq⟩ := v f
    simp [hp,hq])
end

theorem rigid_unit (G : Op) [G.Laws] : Rigid (Bundle.unit G) := by
  intro X Y f
  exact ⟨rfl,rfl⟩

theorem rigid_regular (G : Op) [G.Laws] : Rigid (regularUnit G) := by
  intro X Y f
  exact rigid_unit G (X := .mk (thickening.op.obj X.as))
    (Y := .mk (thickening.op.obj Y.as)) (thickening.op.map f.as).toLoc

theorem rigid_local (G : Op) [G.Laws] : Rigid (localComparison G) :=
  rigid_comp (F := transposition G) (H := regularUnit G) (fun _ => ⟨rfl,rfl⟩) (rigid_regular G)

theorem rigid_direct (G : Op) [G.Laws] : Rigid (direct G) :=
  fun f => ⟨(asNatural G).naturality f.as,rfl⟩

def localDirect (G : Op) [G.Laws] :
    localComparison G ≫ direct G ≅ Bundle.unit (prolonged G) :=
  rigidIso (rigid_comp (rigid_local G) (rigid_direct G))
    (rigid_unit (prolonged G))
    (fun x => congrArg Functor.toCatHom (regular_functor G x.as.unop))

/-- The comparison on regular bundles extends by full faithfulness of restriction. -/
def unique (G : Op) [G.Laws] : direct G ≅ fromThick G :=
  (compareInto G (thin G)).fullyFaithfulFunctor.preimageIso
    (localDirect G ≪≫ (fromThick_regular G).symm)
end Orbifolds.ProlongAction
end

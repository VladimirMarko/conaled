import Applications.Orbifolds.ProlongComparison

/-! Conjugated constraints on the represented action. -/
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
open Opposite
variable {L M : Op} [L.Laws] [M.Laws]

def via (B : Bibundle G K) (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle B)).obj P ≅
      (comparison K X).inverse.obj ((tensorComponent B).obj ((comparison G X).functor.obj P)) :=
  (represents B X).app P

def one (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle (Bibundle.identity G))).obj P ≅ P :=
  via _ P ≪≫ unitTensor P

def cancelVia (B : Bibundle G K) (h : LeftPrincipal B) (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle (opposite B h))).obj ((tensorComponent (bibundle B)).obj P) ≅ P :=
  (tensorComponent (bibundle (opposite B h))).mapIso (via B P) ≪≫
    via (opposite B h) _ ≪≫ cancellation B h P

def move (B : Bibundle G K) (P : Principal (prolonged G) X) :
    (comparison K X).functor.obj ((tensorComponent (bibundle B)).obj P) ≅
      (tensorComponent B).obj ((comparison G X).functor.obj P) :=
  (comparison K X).functor.mapIso (via B P) ≪≫ (tensorComparison B X).app P

def twice (B : Bibundle G K) (C : Bibundle K L) (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle C)).obj ((tensorComponent (bibundle B)).obj P) ≅
      (comparison L X).inverse.obj ((tensorComponent C).obj
        ((tensorComponent B).obj ((comparison G X).functor.obj P))) :=
  via C _ ≪≫ (comparison L X).inverse.mapIso ((tensorComponent C).mapIso (move B P))

def compositor (B : Bibundle G K) (C : Bibundle K L) (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle C)).obj ((tensorComponent (bibundle B)).obj P) ≅
      (tensorComponent (bibundle (tensor B C))).obj P :=
  twice B C P ≪≫ (comparison L X).inverse.mapIso
    (TensorCoherence.associator ((comparison G X).functor.obj P) B C) ≪≫ (via _ P).symm

def cancelOpposite (B : Bibundle G K) (h : LeftPrincipal B) (P : Principal (prolonged K) X) :
    (tensorComponent (bibundle B)).obj
      ((tensorComponent (bibundle (opposite B h))).obj P) ≅ P :=
  compositor (opposite B h) B P ≪≫
    asIso ((TensorMaps.tensorNatTrans (onBridge (oppositeEvaluationIso B h).hom)).app P) ≪≫
    one P

theorem move_map {B C : Bibundle G K} (g : B ⟶ C) (P : Principal (prolonged G) X) :
    (comparison K X).functor.map ((TensorMaps.tensorNatTrans (onBridge g)).app P) ≫
      (move C P).hom =
    (move B P).hom ≫ (TensorMaps.tensorNatTrans g).app ((comparison G X).functor.obj P) := by
  change _ ≫ (comparison K X).functor.map ((represents C X).hom.app P) ≫
    (tensorComparison C X).hom.app P =
    ((comparison K X).functor.map ((represents B X).hom.app P) ≫
      (tensorComparison B X).hom.app P) ≫ _
  rw [← Category.assoc,← Functor.map_comp,represents_map,Functor.map_comp,
    Category.assoc,Category.assoc,tensor_transformation]

theorem move_natural (B : Bibundle G K) {P Q : Principal (prolonged G) X} (f : P ⟶ Q) :
    (comparison K X).functor.map ((tensorComponent (bibundle B)).map f) ≫ (move B Q).hom =
    (move B P).hom ≫ (tensorComponent B).map ((comparison G X).functor.map f) :=
  ((Functor.isoWhiskerRight (represents B X) (comparison K X).functor ≪≫
    tensorComparison B X).hom.naturality f)

private theorem move_step {A D : Type*} [Category A] [Category D] (e : A ≌ D)
    {x y : A} {u v w : D} (a : x ≅ e.inverse.obj u) (b : v ≅ w) (d : u ≅ v)
    (c : y ≅ e.inverse.obj w) :
    e.functor.map ((a ≪≫ e.inverse.mapIso d ≪≫ e.inverse.mapIso b ≪≫ c.symm).hom) ≫
      (e.functor.mapIso c ≪≫ e.counitIso.app w).hom =
    (e.functor.mapIso a ≪≫ e.counitIso.app u).hom ≫ d.hom ≫ b.hom := by
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  rw [← Category.assoc _ (e.functor.map c.hom),← Functor.map_comp,c.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.id_comp]
  erw [e.counitIso.hom.naturality,← Category.assoc _ (e.counitIso.hom.app v),
    e.counitIso.hom.naturality,Category.assoc]
  rfl

theorem move_compositor (B : Bibundle G K) (C : Bibundle K L) (P : Principal (prolonged G) X) :
    (comparison L X).functor.map (compositor B C P).hom ≫ (move (tensor B C) P).hom =
      (move C ((tensorComponent (bibundle B)).obj P)).hom ≫
      (tensorComponent C).map (move B P).hom ≫
      (TensorCoherence.associator ((comparison G X).functor.obj P) B C).hom :=
  move_step (comparison L X) (via C ((tensorComponent (bibundle B)).obj P))
    (TensorCoherence.associator ((comparison G X).functor.obj P) B C)
    ((tensorComponent C).mapIso (move B P)) (via (tensor B C) P)

/-- Compare the two orders of binary composition, including the map of the
associator on the input bibundles. Evaluation is faithful at each parameter. -/
theorem action_pentagon (B : Bibundle G K) (C : Bibundle K L) (D : Bibundle L M)
    (P : Principal (prolonged G) X) :
    (tensorComponent (bibundle D)).map (compositor B C P).hom ≫
      (compositor (tensor B C) D P).hom ≫
      (TensorMaps.tensorNatTrans (onBridge (Bibundle.associator B C D).hom)).app P =
    (compositor C D ((tensorComponent (bibundle B)).obj P)).hom ≫
      (compositor B (tensor C D) P).hom := by
  apply (comparison M X).functor.map_injective
  apply (cancel_mono (move (tensor B (tensor C D)) P).hom).mp
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc]
  rw [move_map, reassoc_of% move_compositor, reassoc_of% move_natural, move_compositor,
    reassoc_of% move_compositor]
  have n : (tensorComponent D).map ((tensorComponent C).map (move B P).hom) ≫
      (TensorCoherence.associator _ C D).hom =
      (TensorCoherence.associator _ C D).hom ≫ (tensorComponent (tensor C D)).map (move B P).hom :=
    TensorCoherence.associator_naturality (move B P).hom C D
  rw [← Functor.map_comp_assoc,move_compositor,Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% n]
  congr 1
  congr 1
  congr 1
  exact TensorCoherence.principal_pentagon _ B C D

end Orbifolds.ProlongAction
end

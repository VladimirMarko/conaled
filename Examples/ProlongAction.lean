import Applications.Orbifolds.ProlongCoherence
import Examples.ProlongTensor

/-! Exercise the stack action on a clutching torsor without a global representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.ProlongAction
open CategoryTheory SquareKit SmoothOpenSite SheafGroupoid Bibundle
open Orbifolds.ProlongTensor Orbifolds.QuarterTurn Examples.SmoothTorsors
open Examples.ProlongTensor SheafGroupoid.Bundle BalancedProduct
open Orbifolds.ProlongAction
local notation "Tmap" => Orbifolds.ProlongTensor.map

def returnBridge := opposite reverse reverse_principal
def prolongedReverse := bibundle reverse
theorem still_principal : prolongedReverse.LeftPrincipal := left reverse_principal

def actionComparison := represents returnBridge (T base)
def cancellation (P : Principal (Orbifolds.ProlongGroupoid.prolonged bigChart.atlasOperations) (T base)) :=
  cancelVia reverse reverse_principal P

def returnCancellation (P : Principal (Orbifolds.ProlongGroupoid.prolonged smallChart.atlasOperations) (T base)) :=
  cancelOpposite reverse reverse_principal P

theorem representatives (s : T base ⟶ ordinarySource prolongedReverse.right (bibundle returnBridge).right)
    (e : s ≫ Tmap (evaluationRaw reverse reverse_principal) = Tmap (diagonal bigChart.atlasOperations)) :
    False := no_pair s e

def display {G : Operations topology} [G.Laws] {X : Sheaf topology Type}
    {P Q : Principal G X} (i : P ≅ Q) : BalancedProduct.total P ≅ BalancedProduct.total Q where
  hom := SplitSheaf.totalMap i.hom.hom
  inv := SplitSheaf.totalMap i.inv.hom
  hom_inv_id := congrArg (fun f : P ⟶ P => SplitSheaf.totalMap f.hom) i.hom_inv_id
  inv_hom_id := congrArg (fun f : Q ⟶ Q => SplitSheaf.totalMap f.hom) i.inv_hom_id

def toTransport := display ((Orbifolds.ProlongAction.tensorIso reverse.right returnBridge).symm ≪≫
  actionComparison.app (Orbifolds.ProlongAction.principal reverse.right))

open EuclideanOpen
theorem visible :
    ∃ (U : SmoothPresentationSite.Siteᵒᵖ) (z : (T point).obj.obj U),
    let x := (Tmap origin).hom.app U z
    let label := fun g : C4 => (Tmap (constantSection point g)).hom.app U z
    (throughTensor ≪≫ toTransport).hom.hom.app U (loopAt U x (label quarterTurn)) ≠
      (throughTensor ≪≫ toTransport).hom.hom.app U (loopAt U x (label 1)) := by
  obtain ⟨U,z,h⟩ := survives
  refine ⟨U,z,?_⟩
  intro x label e
  apply h
  exact (asIso (toTransport.hom.hom.app U)).toEquiv.injective e

section
variable (P : Principal (Orbifolds.ProlongGroupoid.prolonged bigChart.atlasOperations) (T base))
def identityStep := Orbifolds.ProlongAction.one P
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Opposite Orbifolds.ThickDescent
theorem threeSteps :
    (tensorComponent (bibundle reverse)).map (compositor reverse returnBridge P).hom ≫
      (compositor (tensor reverse returnBridge) reverse P).hom ≫
      (TensorMaps.tensorNatTrans (onBridge (Bibundle.associator reverse returnBridge reverse).hom)).app P =
    (compositor returnBridge reverse ((tensorComponent (bibundle reverse)).obj P)).hom ≫
      (compositor reverse (tensor returnBridge reverse) P).hom :=
  action_pentagon reverse returnBridge reverse P

theorem stackStep :
    ((representedStack reverse).hom.as.app (.mk (op (T base)))).toNatTrans.app P =
      (represents reverse (T base)).hom.app P := at_parameter reverse P

theorem changeStep (e : reverse ⟶ reverse) :
    (TensorMaps.tensorNatTrans (onBridge e)).app P ≫ (represents reverse (T base)).hom.app P =
      (represents reverse (T base)).hom.app P ≫ (transportMap e (T base)).app P :=
  represents_map e P
end
end Examples.ProlongAction

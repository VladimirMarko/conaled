import Applications.Orbifolds.ThickDescent
import Examples.ProbeLimits

/-! The varying additive group, and descent for a nonsplit atlas. -/
noncomputable section
namespace Examples.ProlongGroupoid
open CategoryTheory Limits SquareKit SmoothOpenSite SmoothPresentationSite SheafGroupoid
open Orbifolds.ProlongGroupoid Orbifolds.ThickDescent Orbifolds.ProlongTensor
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "L" => SmoothOpenSite.scalar
variable {X : Sh}

def zero (X : Sh) : X ⟶ L := ⟨{
  app U := ↾(fun _ => (0 : Carrier U.unop.unop))
  naturality := by
    intro U V f
    ext x
    exact (map_zero (smoothMap f.unop.unop).toAlgHom).symm }⟩

def neg : L ⟶ L := ⟨{
  app U := ↾(fun x : Carrier U.unop.unop => -x)
  naturality := by
    intro U V f
    ext x
    exact (map_neg (smoothMap f.unop.unop).toAlgHom x).symm }⟩

def add (a b : X ⟶ L) : X ⟶ L := ⟨{
  app U := ↾(fun x => (a.hom.app U x : Carrier U.unop.unop) + b.hom.app U x)
  naturality := by
    intro U V f
    ext x
    have h (k : X ⟶ L) := ConcreteCategory.congr_hom (k.hom.naturality f) x
    exact (congrArg₂ (· + ·) (h a) (h b)).trans ((smoothMap f.unop.unop).map_add _ _).symm }⟩

def additive : Operations SmoothOpenSite.topology where
  objects := ⊤_ Sh
  arrows := L
  source := terminal.from _
  target := terminal.from _
  unit := zero _
  inverse := neg
  comp := add (pullback.fst _ _) (pullback.snd _ _)
  unit_source := Subsingleton.elim _ _
  unit_target := Subsingleton.elim _ _
  inverse_source := Subsingleton.elim _ _
  inverse_target := Subsingleton.elim _ _
  comp_source := Subsingleton.elim _ _
  comp_target := Subsingleton.elim _ _

theorem comp_map {a b c : additive.Object X} (f : additive.Arrow a b) (g : additive.Arrow b c) :
    (f.comp _ g).map = add f.map g.map := by
  change add (pullback.lift f.map g.map _ ≫ pullback.fst _ _)
    (pullback.lift f.map g.map _ ≫ pullback.snd _ _) = _
  erw [pullback.lift_fst,pullback.lift_snd]


instance additiveLaws : additive.Laws where
  id_comp f := by
    apply Operations.Arrow.ext
    rw [comp_map]
    ext U x
    exact zero_add (show Carrier U.unop.unop from f.map.hom.app U x)
  comp_id f := by
    apply Operations.Arrow.ext
    rw [comp_map]
    ext U x
    exact add_zero (show Carrier U.unop.unop from f.map.hom.app U x)
  assoc f g h := by
    apply Operations.Arrow.ext
    rw [comp_map,comp_map,comp_map,comp_map]
    ext U x
    exact add_assoc (show Carrier U.unop.unop from f.map.hom.app U x)
      (g.map.hom.app U x) (h.map.hom.app U x)
  inv_comp f := by
    apply Operations.Arrow.ext
    rw [comp_map]
    ext U x
    exact neg_add_cancel (show Carrier U.unop.unop from f.map.hom.app U x)
  comp_inv f := by
    apply Operations.Arrow.ext
    rw [comp_map]
    ext U x
    exact add_neg_cancel (show Carrier U.unop.unop from f.map.hom.app U x)

def origin (X : Sh) : (prolonged additive).Object X :=
  ⟨evaluateEquiv.symm (terminal.from _)⟩

def translations (X : Sh) : (origin X ⟶ origin X) ≃ (thick X ⟶ L) :=
  (automorphisms additive (origin X)).trans {
    toFun := fun f => f.map
    invFun := fun f => ⟨f,terminalIsTerminal.hom_ext _ _,terminalIsTerminal.hom_ext _ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem compose (a b : origin X ⟶ origin X) :
    translations X (a ≫ b) = add (translations X a) (translations X b) := by
  change ((evaluation additive X).map (a ≫ b)).map = _
  rw [Functor.map_comp]
  exact comp_map _ _

open Examples.ProbeLimits Orbifolds.ThickBundles

theorem hard_descent :
    ((Bundle.pseudofunctor Examples.ProlongTensor.smallChart.atlasOperations).toDescentData
      (fun _ : Unit => H (coverMap hard))).IsEquivalence :=
  (effective _ (coverMap hard)).2

open Orbifolds.QuarterTurn
local notation "A" => Examples.ProlongTensor.ambient

def center : (prolonged A).Object (T Examples.SmoothTorsors.point) :=
  ⟨Orbifolds.ProlongTensor.map Examples.ProlongTensor.origin⟩

def loop (g : C4) : center ⟶ center :=
  ⟨Orbifolds.ProlongTensor.map (Examples.ProlongTensor.rotation g),
    (Examples.ProlongTensor.loops g).1,(Examples.ProlongTensor.loops g).2⟩

theorem retained :
    (evaluation A _).map (loop quarterTurn) ≠ (evaluation A _).map (loop 1) := by
  intro h
  exact Examples.ProlongTensor.distinct
    (congrArg Operations.Arrow.map ((evaluation A _).map_injective h))

open Bundle Bibundle

def liftHard := (comparison Examples.ProlongTensor.smallChart.atlasOperations Examples.ProlongTensor.base).inverse.obj hard

def recoverHard : (comparison Examples.ProlongTensor.smallChart.atlasOperations Examples.ProlongTensor.base).functor.obj liftHard ≅ hard :=
  (comparison Examples.ProlongTensor.smallChart.atlasOperations Examples.ProlongTensor.base).counitIso.app hard

def keptMaps : (liftHard ⟶ liftHard) ≃ (hard ⟶ hard) :=
  ((comparison Examples.ProlongTensor.smallChart.atlasOperations Examples.ProlongTensor.base).fullyFaithfulFunctor.homEquiv).trans
    (Iso.homCongr recoverHard recoverHard)

def scalarRegular :
    regularFunctor (prolonged additive) ⋙ (comparison additive X).functor ≅
      evaluation additive X ⋙ regularFunctor additive := comparison_regular _ _

def inverseAtlas :=
  cancellation Examples.ProlongTensor.forward Examples.ProlongTensor.principal liftHard

def changeAtlas (r : X ⟶ Examples.ProlongTensor.base) :=
  parameterComparison Examples.ProlongTensor.forward r liftHard

def fromPairs {G K : Operations SmoothOpenSite.topology} [G.Laws] [K.Laws]
    (B : Bibundle G K) (V : Principal G X) {Y : Sh} (x : Y ⟶ T X) :
    (transport B Y).obj ((comparison G Y).inverse.obj (Bundle.reindex V (evaluate x))) ≅
      (comparison K Y).inverse.obj (Bundle.reindex ((tensorComponent B).obj V) (evaluate x)) :=
  onInput B _ ≪≫ (comparison K Y).inverse.mapIso (evaluatedTensor V B.right B.left x)

open Examples.ProlongTensor BalancedProduct

theorem no_evaluated_pair
    (s : thick (T base) ⟶ ordinarySource reverse.right
      (opposite reverse reverse_principal).right)
    (e : s ≫ evaluationRaw reverse reverse_principal =
      evaluate (Orbifolds.ProlongTensor.map (diagonal bigChart.atlasOperations))) :
    False := by
  apply no_pair (evaluateEquiv.symm s)
  apply evaluateEquiv.injective
  change evaluate (_ ≫ Orbifolds.ProlongTensor.map _) = evaluate _
  rw [evaluate_map,Orbifolds.ProlongGroupoid.read,e]
  rfl


open SheafRelation SheafFunction

def affinePair (Y : Sh) : (product SmoothOpenSite.infinitesimal Y ⟶ L) ≃ (Y ⟶ L) × (Y ⟶ L) :=
  let exponential : (product SmoothOpenSite.infinitesimal Y ⟶ L) ≃ (Y ⟶ SmoothOpenSite.functions) :=
    ⟨curry,uncurry,beta,eta⟩
  let split : (Y ⟶ product L L) ≃ (Y ⟶ L) × (Y ⟶ L) :=
    ⟨fun h => (h ≫ fst _ _,h ≫ snd _ _),fun p => SheafRelation.lift p.1 p.2,
      fun _ => rfl,fun _ => rfl⟩
  exponential.trans ((Iso.homCongr (Iso.refl Y) SmoothOpenSite.kl.symm).trans split)

/-- Two KL expansions of the stabilizer, retaining the mixed direction. -/
def coefficients (X : Sh) :
    (origin X ⟶ origin X) ≃ ((X ⟶ L) × (X ⟶ L)) × ((X ⟶ L) × (X ⟶ L)) :=
  (translations X).trans ((affinePair _).trans (Equiv.prodCongr (affinePair X) (affinePair X)))


def hardUnit := unitTensor liftHard

theorem change_square (g : Examples.ProlongTensor.forward ⟶ Examples.ProlongTensor.forward) :
    (Orbifolds.ThickDescent.comparison bigChart.atlasOperations Examples.ProlongTensor.base).functor.map
      ((transportMap g Examples.ProlongTensor.base).app liftHard) ≫
        (tensorComparison forward Examples.ProlongTensor.base).hom.app liftHard =
      (tensorComparison forward Examples.ProlongTensor.base).hom.app liftHard ≫
        (TensorMaps.tensorNatTrans g).app
          ((Orbifolds.ThickDescent.comparison smallChart.atlasOperations
            Examples.ProlongTensor.base).functor.obj liftHard) :=
  tensor_transformation g liftHard

theorem hard_overlaps :
    IsPullback (H (first (Orbifolds.ThickBundles.coverMap hard)))
      (H (second (Orbifolds.ThickBundles.coverMap hard)))
      (H (Orbifolds.ThickBundles.coverMap hard)) (H (Orbifolds.ThickBundles.coverMap hard)) :=
  double_overlap _

end Examples.ProlongGroupoid

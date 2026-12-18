import Applications.Orbifolds.AtlasBibundle
import Applications.Orbifolds.TangentIteration
import SquareKit.SheafGroupoidBundlePullback
import Applications.Orbifolds.AtlasProbe
import SquareKit.SheafGroupoidBibundleEquivalence
import SquareKit.SheafGroupoidBibundleStackTensorCoherence
import SquareKit.SheafGroupoidLeftActionTotal

/-! Balanced products at independent dual stages. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongTensor
open CategoryTheory Opposite SquareKit SmoothOpenSite SmoothPresentationSite AtlasProbe
open SheafGroupoid SheafGroupoid.Bundle SheafGroupoid.Bundle.BalancedProduct
open SheafGroupoid.Bibundle

local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
abbrev T (X : Sh) := dualSheaf (dualSheaf X)
abbrev D (U : Siteᵒᵖ) := dualStages.obj (dualStages.obj U)
abbrev map {X Y : Sh} (f : X ⟶ Y) := prolongMap (prolongMap f)

variable {X Y Z : Sh} {G H K : Op} [G.Laws] [H.Laws] [K.Laws]

theorem cover (f : X ⟶ Y) [Presheaf.IsLocallySurjective SmoothOpenSite.topology f.hom] :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (map f).hom :=
  prolongSurjective (prolongMap f)

theorem both (P : Bibundle G H) (h : LeftPrincipal P) :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (map P.right.toAction.projection).hom ∧
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (map (BalancedProduct.anchor P.right)).hom := by
  let _ := h.locallySurjective
  exact ⟨cover _,cover _⟩

variable (P : Principal H X) (Q : Principal K H.objects) (L : LeftAction Q)

/-- Balance only at thick stages. The codomain need not be a prolongation. -/
def Balanced (e : T (ordinarySource P Q) ⟶ Y) : Prop :=
  ∀ (U : Siteᵒᵖ) (a : X.obj.obj (D U)) (m n : H.Section (D U)) (h : n ⟶ m)
    (p : Fiber H X P.family (X.obj.elementsMk (D U) a) m) (k : K.Section (D U))
    (q : Fiber K H.objects Q.family (atSection n) k),
    let x := X.obj.elementsMk (D U) a
    e.hom.app U (pairPoint P Q x n (P.act x h p) k q) =
      e.hom.app U (pairPoint P Q x m p k (L.act h k q))

abbrev quotient := map (balancedMap P Q L)

theorem invariant : Balanced P Q L (quotient P Q L) := by
  intro U a m n h p k q
  exact balancedMap_balancing P Q L (X.obj.elementsMk (D U) a) h p k q

theorem descends (e : T (ordinarySource P Q) ⟶ Y) (he : Balanced P Q L e)
    (g h : Z ⟶ T (ordinarySource P Q))
    (eq : g ≫ quotient P Q L = h ≫ quotient P Q L) : g ≫ e = h ≫ e := by
  apply Sheaf.hom_ext
  ext U z
  have hz := congrArg (fun k : Z ⟶ T (BalancedProduct.total (compositionRightBundle P Q L)) =>
    k.hom.app U z) eq
  change (balancedMap P Q L).hom.app (D U) (g.hom.app U z) =
    (balancedMap P Q L).hom.app (D U) (h.hom.app U z) at hz
  change e.hom.app U (g.hom.app U z) = e.hom.app U (h.hom.app U z)
  generalize g.hom.app U z = gp at hz ⊢
  generalize h.hom.app U z = hp at hz ⊢
  rcases gp with ⟨⟨⟨x,m⟩,p⟩,⟨⟨⟨m',k⟩,q⟩,r⟩⟩
  rcases hp with ⟨⟨⟨y,n⟩,p'⟩,⟨⟨⟨n',l⟩,q'⟩,s⟩⟩
  change m' = m at r
  change n' = n at s
  subst m' n'
  have outer : (x,k) = (y,l) := congrArg Sigma.fst hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj outer
  let b := X.obj.elementsMk (D U) x
  have v := (balancedMap_kernel P Q L b ⟨m⟩ ⟨n⟩ p p' ⟨k⟩ q q').mp hz
  have t := he U x ⟨n⟩ ⟨m⟩ (connector P b p' p) p' ⟨k⟩ q
  dsimp only at t
  rw [connector_spec,v] at t
  exact t

instance effective : EffectiveEpi (quotient P Q L) := by
  let _ := cover (balancedMap P Q L)
  infer_instance

abbrev result := T (BalancedProduct.total (compositionRightBundle P Q L))

def descend (e : T (ordinarySource P Q) ⟶ Y) (he : Balanced P Q L e) :
    result P Q L ⟶ Y :=
  EffectiveEpi.desc (quotient P Q L) e (descends P Q L e he)

theorem factor (e : T (ordinarySource P Q) ⟶ Y) (he : Balanced P Q L e) :
    quotient P Q L ≫ descend P Q L e he = e :=
  EffectiveEpi.fac _ _ _

/-- The defining observation of the balanced tensor, computed independently
of a choice of quotient. -/
def IsTensor (q : T (ordinarySource P Q) ⟶ Z) : Prop :=
  Balanced P Q L q ∧ ∀ (Y : Sh) (e : T (ordinarySource P Q) ⟶ Y),
    Balanced P Q L e → ∃! k : Z ⟶ Y, q ≫ k = e

theorem preserved : IsTensor P Q L (quotient P Q L) :=
  ⟨invariant _ _ _,fun _ e he => ⟨descend P Q L e he,factor P Q L e he,
    fun _ eq => (cancel_epi (quotient P Q L)).mp (eq.trans (factor P Q L e he).symm)⟩⟩

variable (q : T (ordinarySource P Q) ⟶ Z) (hq : IsTensor P Q L q)
include hq in
theorem tensor_ext (f g : Z ⟶ Y) (eq : q ≫ f = q ≫ g) : f = g := by
  have h : Balanced P Q L (q ≫ g) :=
    fun U a m n b p k t => congrArg (g.hom.app U) (hq.1 U a m n b p k t)
  exact (hq.2 Y _ h).unique eq rfl

/-- From the balanced product of the prolonged actions to the
prolongation of their balanced product. -/
def comparison (hq : IsTensor P Q L q) : Z ≅ result P Q L where
  hom := (hq.2 _ _ (invariant P Q L)).choose
  inv := descend P Q L q hq.1
  hom_inv_id := by
    apply tensor_ext P Q L q hq
    rw [← Category.assoc,(hq.2 _ _ (invariant P Q L)).choose_spec.1,
      factor,Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (quotient P Q L)).mp
    rw [← Category.assoc,factor,(hq.2 _ _ (invariant P Q L)).choose_spec.1,Category.comp_id]

theorem comparison_pair (hq : IsTensor P Q L q) :
    q ≫ (comparison P Q L q hq).hom = quotient P Q L :=
  (hq.2 _ _ (invariant P Q L)).choose_spec.1

/-- Restrict along a map of arbitrary parameter sheaves. -/
theorem parameter {W : Sh} (hq : IsTensor P Q L q) (z : Y ⟶ T (ordinarySource P Q)) (f : W ⟶ Y) :
    (f ≫ z ≫ q) ≫ (comparison P Q L q hq).hom = f ≫ z ≫ quotient P Q L := by
  rw [Category.assoc,Category.assoc,comparison_pair]

/-- Map principal isomorphisms to maps of double-stage total spaces. -/
def totals : Principal H X ⥤ Sh where
  obj V := T (BalancedProduct.total V)
  map f := map (SplitSheaf.totalMap f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

def unit (P : Principal H X) :
    result P (Bibundle.identity H).right (Bibundle.identity H).left ≅
      T (BalancedProduct.total P) :=
  totals.mapIso (TensorCoherence.rightUnitor P)

def associate (B : Bibundle G H) (C : Bibundle H K) (V : Principal G X) :
    result (compositionRightBundle V B.right B.left) C.right C.left ≅
      result V (tensor B C).right (tensor B C).left :=
  totals.mapIso (TensorCoherence.associator V B C)

theorem associate_point (B : Bibundle G H) (C : Bibundle H K) (V : Principal G X)
    (U : Siteᵒᵖ) (a : X.obj.obj (D U)) (g : G.Section (D U))
    (t : Fiber G X V.family (X.obj.elementsMk (D U) a) g)
    (h : H.Section (D U)) (p : Fiber H G.objects B.right.family (atSection g) h)
    (k : K.Section (D U)) (q : Fiber K H.objects C.right.family (atSection h) k) :
    let x := X.obj.elementsMk (D U) a
    (associate B C V).hom.hom.app U
      ⟨(a,k.val),BalancedFactorization.tensorPoint (compositionRightBundle V B.right B.left)
        C.right C.left x h (BalancedFactorization.tensorPoint V B.right B.left x g t h p) k q⟩ =
      ⟨(a,k.val),BalancedFactorization.tensorPoint V (tensor B C).right (tensor B C).left x g t k
        (BalancedFactorization.tensorPoint B.right C.right C.left (atSection g) h p k q)⟩ := by
  exact congrArg (fun w => Sigma.mk (a,k.val) w)
    (TensorCoherence.associator_tensorPoint V B C (X.obj.elementsMk (D U) a) g t h p k q)

/-- The evaluation of a biprincipal bibundle against its opposite. -/
def evaluation (B : Bibundle G H) (hb : LeftPrincipal B) :
    result B.right (opposite B hb).right (opposite B hb).left ≅
      T (BalancedProduct.total (Bibundle.identity G).right) :=
  totals.mapIso (asIso (Bibundle.evaluation B hb).toMap)

theorem inverse_pair (B : Bibundle G H) (hb : LeftPrincipal B) :
    quotient B.right (opposite B hb).right (opposite B hb).left ≫ (evaluation B hb).hom =
      map (evaluationRaw B hb) :=
  congrArg (fun f => map f) (evaluationFamily_fac B hb)

theorem transport (i : result P Q L ≅ Y) :
    IsTensor P Q L (quotient P Q L ≫ i.hom) := by
  refine ⟨fun U a m n b p k t => congrArg (i.hom.hom.app U)
    (invariant P Q L U a m n b p k t),?_⟩
  intro W e he
  obtain ⟨f,hf,hu⟩ := (preserved P Q L).2 W e he
  refine ⟨i.inv ≫ f,by simp [hf],?_⟩
  intro g hg
  have e := hu (i.hom ≫ g) (by dsimp only; rw [← Category.assoc,hg])
  rw [← e,Iso.inv_hom_id_assoc]

theorem opposite_tensor (B : Bibundle G H) (hb : LeftPrincipal B) :
    IsTensor B.right (opposite B hb).right (opposite B hb).left (map (evaluationRaw B hb)) := by
  rw [← inverse_pair]
  exact transport _ _ _ _

/-- Pull back both inputs into a single pair of thick sections. -/
def matched (U : Siteᵒᵖ) :
    (T (ordinarySource P Q)).obj.obj U ≃
      {z : (T (BalancedProduct.total P)).obj.obj U × (T (BalancedProduct.total Q)).obj.obj U //
        (map (BalancedProduct.anchor P)).hom.app U z.1 =
          (map Q.toAction.projection).hom.app U z.2} where
  toFun z := ⟨(z.1,z.2.val),z.2.property.symm⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem matched_restrict {U V : Siteᵒᵖ} (f : U ⟶ V) (z : (T (ordinarySource P Q)).obj.obj U) :
    (matched P Q V ((T (ordinarySource P Q)).obj.map f z)).val =
      ((T (BalancedProduct.total P)).obj.map f (matched P Q U z).val.1,
       (T (BalancedProduct.total Q)).obj.map f (matched P Q U z).val.2) := rfl

def rightAct : T (Bundle.total (ActionDomain P)) ⟶ T (Bundle.total P) :=
  map (actionTotal P)

def leftAct : T (Bundle.total (LeftActionDomain Q)) ⟶ T (Bundle.total Q) :=
  map (leftActionTotal Q L)

theorem left_pair (U : Siteᵒᵖ) {m n : H.Section (D U)} (h : m ⟶ n)
    (k : K.Section (D U)) (z : Fiber K H.objects Q.family (atSection m) k) :
    (leftAct Q L).hom.app U (leftPair Q h k z) = ⟨(n.val,k.val),L.act h k z⟩ :=
  leftActionTotal_pair Q L h k z

theorem right_assoc :
    map (composeArrows P) ≫ rightAct P = map (afterFirst P) ≫ rightAct P :=
  congrArg (fun f => map f) (actionTotal_assoc P)

open SheafRelation
local notation "I" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

def evaluate {Y Z : Sh} (h : Y ⟶ T Z) : product I (product I Y) ⟶ Z :=
  AtlasProbe.read (AtlasProbe.read h)

theorem evaluate_map (r : Y ⟶ Z) (h : X ⟶ T Y) :
    evaluate (h ≫ map r) = evaluate h ≫ r :=
  AtlasProbe.repeat_read r h

theorem evaluate_pair (s : Y ⟶ T (ordinarySource P Q)) :
    evaluate (s ≫ quotient P Q L) = evaluate s ≫ balancedMap P Q L :=
  evaluate_map _ _

theorem evaluate_parameter (f : Y ⟶ X) (h : X ⟶ T Z) :
    evaluate (f ≫ h) =
      SheafFunction.parameterMap I (SheafFunction.parameterMap I f) ≫ evaluate h := rfl

theorem unit_pair (B : Bibundle G H) (U : Siteᵒᵖ) (x : G.Section (D U))
    (k : H.Section (D U)) (z : Fiber H G.objects B.right.family (atSection x) k) :
    (unit B.right).inv.hom.app U ⟨(x.val,k.val),z⟩ =
      (quotient B.right (Bibundle.identity H).right (Bibundle.identity H).left).hom.app U
        (pairPoint _ _ (atSection x) k z k (identityPoint k)) := by
  exact congrArg (fun t => Sigma.mk (x.val,k.val) t) (rightUnitFamily_pair B (atSection x) k z)

theorem restrict_zero (f : X ⟶ Y) :
    prolongMap f ≫ dualSheafZero Y = dualSheafZero X ≫ f := by
  ext U z
  exact (NatTrans.naturality_apply f.hom (SmoothGeometricKL.stageMap (dualZero U.unop.unop)) z).symm

theorem reflect (f : X ⟶ Y) (s : dualSheaf Y ⟶ dualSheaf X)
    (hs : s ≫ prolongMap f = 𝟙 _) :
    (AtlasProbe.constant Y ≫ s ≫ dualSheafZero X) ≫ f = 𝟙 _ := by
  rw [Category.assoc,Category.assoc,← restrict_zero,← Category.assoc s,hs,
    Category.id_comp,AtlasProbe.constant_zero]

theorem detects (f g : X ⟶ Y) (e : prolongMap f = prolongMap g) : f = g := by
  have h (k : X ⟶ Y) : AtlasProbe.constant X ≫ prolongMap k ≫ dualSheafZero Y = k := by
    rw [restrict_zero,← Category.assoc,AtlasProbe.constant_zero,Category.id_comp]
  exact (h f).symm.trans ((congrArg (fun k => AtlasProbe.constant X ≫ k ≫ dualSheafZero Y) e).trans (h g))

section Maps
variable {V V' : Principal H X} {B B' : Bibundle H K} (f : Bundle.Map V V') (g : B ⟶ B')

theorem map_pair :
    quotient V B.right B.left ≫ totals.map (TensorMaps.map f g) =
      map (TensorMaps.rawBoth f g) ≫ quotient V' B'.right B'.left :=
  congrArg (fun k => map k) (TensorMaps.mapFamily_fac f g)

theorem map_restrict (r : Y ⟶ X) :
    totals.map (TensorMaps.map (f.reindex r) g) ≫
        totals.map (BalancedFactorization.baseChangeMap V' B'.right B'.left r) =
      totals.map (BalancedFactorization.baseChangeMap V B.right B.left r) ≫
        totals.map ((TensorMaps.map f g).reindex r) :=
  congrArg (fun k => totals.map k) (TensorMaps.map_baseChange f g r)

theorem evaluate_arrow (s : Y ⟶ result V B.right B.left) :
    evaluate (s ≫ totals.map (TensorMaps.map f g)) =
      evaluate s ≫ SplitSheaf.totalMap (TensorMaps.map f g).hom :=
  evaluate_map _ _

end Maps

theorem anchors :
    quotient P Q L ≫ map (compositionRightBundle P Q L).toAction.projection =
      map (ordinarySecond P Q) ≫ map P.toAction.projection ∧
    quotient P Q L ≫ map (BalancedProduct.anchor (compositionRightBundle P Q L)) =
      map (ordinaryFirst P Q) ≫ map (BalancedProduct.anchor Q) :=
  ⟨congrArg (fun k => map k) (balancedMap_projection P Q L),
   congrArg (fun k => map k) (balancedMap_anchor P Q L)⟩

theorem right_pair (B : Bibundle G H) (U : Siteᵒᵖ) (x : G.Section (D U))
    {m n : H.Section (D U)} (h : m ⟶ n)
    (z : Fiber H G.objects B.right.family (atSection x) n) :
    (rightAct B.right).hom.app U (rightPair B.right x h z) =
      ⟨(x.val,m.val),B.right.act (atSection x) h z⟩ :=
  actionTotal_rightPair B.right x h z

theorem left_unit : map (leftUnitInput Q) ≫ leftAct Q L = 𝟙 _ :=
  congrArg (fun k => map k) (leftUnitInput_action Q L)

/-- The inverse bibundle cancels on every prolonged principal input. -/
def cancel (B : Bibundle G H) (hb : LeftPrincipal B) (V : Principal G X) :
    result (compositionRightBundle V B.right B.left) (opposite B hb).right
      (opposite B hb).left ≅ T (BalancedProduct.total V) :=
  associate B (opposite B hb) V ≪≫
    totals.mapIso (asIso (TensorMaps.map (Bundle.Map.ident V) (Bibundle.evaluation B hb))) ≪≫
    unit V

theorem evaluate_comparison (hq : IsTensor P Q L q) (s : Y ⟶ T (ordinarySource P Q)) :
    evaluate (s ≫ q ≫ (comparison P Q L q hq).hom) =
      evaluate s ≫ balancedMap P Q L := by
  rw [comparison_pair,evaluate_pair]

/-- Any implementation of the tensor map that acts correctly on pairs
commutes with the comparison, including on sections that lift only locally. -/
theorem natural {V V' : Principal H X} {B B' : Bibundle H K}
    (f : Bundle.Map V V') (g : B ⟶ B')
    (a : T (ordinarySource V B.right) ⟶ Y) (ha : IsTensor V B.right B.left a)
    (b : T (ordinarySource V' B'.right) ⟶ Z) (hb : IsTensor V' B'.right B'.left b)
    (k : Y ⟶ Z) (hk : a ≫ k = map (TensorMaps.rawBoth f g) ≫ b) :
    k ≫ (comparison _ _ _ b hb).hom =
      (comparison _ _ _ a ha).hom ≫ totals.map (TensorMaps.map f g) := by
  apply tensor_ext _ _ _ a ha
  rw [← Category.assoc,hk,Category.assoc,comparison_pair,
    ← Category.assoc a,comparison_pair,map_pair]

section Families
open BalancedFactorization
abbrev thick (Y : Sh) := product I (product I Y)

def evaluateEquiv : (Y ⟶ T X) ≃ (thick Y ⟶ X) :=
  VerticalFamilies.paths.trans VerticalFamilies.paths

variable (x : Y ⟶ T X)

abbrev Over (V : Principal H X) :=
  {s : Y ⟶ T (Bundle.total V) // s ≫ map (Bundle.projection V) = x}

abbrev Sections (V : Principal H X) :=
  {s : thick Y ⟶ Bundle.total (Bundle.reindex V (evaluate x)) //
    s ≫ Bundle.projection (Bundle.reindex V (evaluate x)) = 𝟙 _}

/-- Evaluation identifies sections over x with sections on the thick parameter. -/
def evaluateSections (V : Principal H X) : Over x V ≃ Sections x V :=
  let r := evaluate x
  let pb := reindex_isPullback V r
  let E : Over x V ≃ {s : thick Y ⟶ Bundle.total V // s ≫ Bundle.projection V = r} :=
    Equiv.subtypeEquiv evaluateEquiv fun s => by
      change _ ↔ evaluate s ≫ _ = evaluate x
      rw [← evaluate_map]
      exact (evaluateEquiv.injective.eq_iff).symm
  E.trans {
    toFun s := ⟨pb.lift s.val (𝟙 _) (s.property.trans (Category.id_comp r).symm),
      pb.lift_snd _ _ _⟩
    invFun s := ⟨s.val ≫ reindexTotalMap V r,by
      rw [Category.assoc,pb.w,← Category.assoc,s.property,Category.id_comp]⟩
    left_inv s := Subtype.ext (pb.lift_fst _ _ _)
    right_inv s := by
      apply Subtype.ext
      exact pb.hom_ext (pb.lift_fst _ _ _) ((pb.lift_snd _ _ _).trans s.property.symm) }

def evaluatedTensor :
    compositionRightBundle (Bundle.reindex P (evaluate x)) Q L ≅
      Bundle.reindex (compositionRightBundle P Q L) (evaluate x) :=
  baseChangeIso P Q L (evaluate x)

theorem evaluatedTensor_natural {V V' : Principal H X} {B B' : Bibundle H K}
    (f : Bundle.Map V V') (g : B ⟶ B') :
    (TensorMaps.map (f.reindex (evaluate x)) g).comp
        (evaluatedTensor V' B'.right B'.left x).hom =
      (evaluatedTensor V B.right B.left x).hom.comp
        ((TensorMaps.map f g).reindex (evaluate x)) :=
  TensorMaps.map_baseChange f g (evaluate x)

theorem evaluateSections_forget (V : Principal H X) (s : Over x V) :
    (evaluateSections x V s).val ≫ reindexTotalMap V (evaluate x) = evaluate s.val :=
  (reindex_isPullback V (evaluate x)).lift_fst _ _ _

theorem evaluateSections_anchor (V : Principal H X) (s : Over x V) :
    (evaluateSections x V s).val ≫ BalancedProduct.anchor (Bundle.reindex V (evaluate x)) =
      evaluate (s.val ≫ map (BalancedProduct.anchor V)) := by
  rw [evaluate_map,← evaluateSections_forget x V s,Category.assoc]
  rfl

theorem evaluateSections_map {V W : Principal H X} (f : Bundle.Map V W) (s : Over x V)
    (t : Over x W) (e : t.val = s.val ≫ map f.totalMap) :
    (evaluateSections x V s).val ≫ (f.reindex (evaluate x)).totalMap =
      (evaluateSections x W t).val := by
  apply (reindex_isPullback W (evaluate x)).hom_ext
  · rw [evaluateSections_forget,e,evaluate_map,← evaluateSections_forget x V s,
      Category.assoc,Category.assoc]
    rfl
  · rw [Category.assoc,Bundle.Map.totalMap_projection]
    exact (evaluateSections x V s).property.trans (evaluateSections x W t).property.symm

/-- Compare tensoring after evaluation with evaluating a tensor map.
The input section is arbitrary, even if it has no global pair representative. -/
theorem evaluatedTensor_map {V V' : Principal H X} {B B' : Bibundle H K}
    (f : Bundle.Map V V') (g : B ⟶ B')
    (s : Over x (compositionRightBundle V B.right B.left))
    (t : Over x (compositionRightBundle V' B'.right B'.left))
    (e : t.val = s.val ≫ totals.map (TensorMaps.map f g))
    (u : thick Y ⟶ Bundle.total (compositionRightBundle (Bundle.reindex V (evaluate x))
      B.right B.left))
    (hu : u ≫ (evaluatedTensor V B.right B.left x).hom.totalMap =
      (evaluateSections x _ s).val) :
    u ≫ (TensorMaps.map (f.reindex (evaluate x)) g).totalMap ≫
        (evaluatedTensor V' B'.right B'.left x).hom.totalMap =
      (evaluateSections x _ t).val := by
  rw [← evaluateSections_map x (TensorMaps.map f g) s t e,← hu,Category.assoc]
  exact congrArg (fun k => u ≫ Bundle.Map.totalMap k) (evaluatedTensor_natural x f g)

end Families

def leftUnit (B : Bibundle G H) :
    result (Bibundle.identity G).right B.right B.left ≅ T (BalancedProduct.total B.right) :=
  (totals.mapIso (asIso (leftUnitInverse B).toMap)).symm

theorem leftUnit_pair (B : Bibundle G H) (U : Siteᵒᵖ) (x : G.Section (D U))
    (k : H.Section (D U)) (z : Fiber H G.objects B.right.family (atSection x) k) :
    (leftUnit B).inv.hom.app U ⟨(x.val,k.val),z⟩ =
      (quotient (Bibundle.identity G).right B.right B.left).hom.app U
        (pairPoint _ _ (atSection x) x (identityPoint x) k z) := by
  exact congrArg (fun t => Sigma.mk (x.val,k.val) t) (leftUnitFamily_pair B (atSection x) k z)


section Refinement
open SmoothQuotientProbe SmoothGeometricKL
variable {C : Type} [Group C] {M V : Sh}
variable (a : SheafActionQuotient.Action (locallyConstantGroup C) M)
  (p : X ⟶ M) (r : V ⟶ X)

abbrev chart := Chart.canonical (SheafGroupoidCompletion.operations a (Iso.refl _)) p p
abbrev refinement := atlasBibundle (chart a (r ≫ p)) (chart a p) r rfl

def labels (U : Siteᵒᵖ) (v : V.obj.obj U) (x : X.obj.obj U) :
    Fiber (chart a p).atlasOperations V (refinement a p r).right.family
      (V.obj.elementsMk U v) ⟨x⟩ ≃
    {g : (locallyConstantGroupSheaf C).obj.obj U //
      a.act U g (p.hom.app U x) = (r ≫ p).hom.app U v} := by
  let m := (⟨x⟩ : (chart a p).atlasOperations.Section U)
  let n := (⟨r.hom.app U v⟩ : (chart a p).atlasOperations.Section U)
  let A := (chart a p).atlasOperations
  let E := (chart a p).atlasArrowEquiv (m.represent A) (n.represent A)
  let F := (chart a p).arrowEquiv (m.represent A).map (n.represent A).map
  let B := SheafGroupoidCompletion.operations a (Iso.refl _)
  let i := (⟨p.hom.app U x⟩ : B.Section U)
  let j := (⟨(r ≫ p).hom.app U v⟩ : B.Section U)
  let L : B.SectionArrow i j ≃ {g : (locallyConstantGroupSheaf C).obj.obj U //
      a.act U g (p.hom.app U x) = (r ≫ p).hom.app U v} :=
    (B.sectionArrowEquiv i j).trans {
      toFun z := ⟨z.val.1,by
        have t := z.property.2
        change a.act U z.val.1 z.val.2 = _ at t
        rw [show p.hom.app U x = z.val.2 from z.property.1.symm]
        exact t⟩
      invFun z := ⟨(z.val,p.hom.app U x),rfl,z.property⟩
      left_inv z := Subtype.ext (Prod.ext rfl z.property.1.symm)
      right_inv _ := rfl }
  have h (y : X.obj.obj U) :
      (sectionEquiv (F := X) (U := U)).symm y ≫ p =
        sectionEquiv.symm (p.hom.app U y) := by
    apply sectionEquiv.injective
    rw [sectionEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  let W : B.Arrow ⟨(m.represent A).map ≫ p⟩ ⟨(n.represent A).map ≫ p⟩ ≃ B.SectionArrow i j := by
    exact Equiv.cast (congrArg₂ B.Arrow
      (congrArg (fun f => (⟨f⟩ : B.Object _)) (h x))
      (congrArg (fun f => (⟨f⟩ : B.Object _)) (h (r.hom.app U v))))
  exact (regularFiberEquiv A _ (V.obj.elementsMk U v) m).trans
    (E.trans (F.trans (W.trans L)))


def twiceLabels (C : Type) [Group C] (U : Siteᵒᵖ) :
    (locallyConstantGroupSheaf C).obj.obj U ≃
      (locallyConstantGroupSheaf C).obj.obj (D U) :=
  (constantGroupDualEquiv C U.unop.unop).trans (constantGroupDualEquiv C (dual U.unop.unop))

def bridgeFiber (U : Siteᵒᵖ) (v : V.obj.obj (D U)) (x : X.obj.obj (D U)) :
    Fiber (atlas a p).atlasOperations (T V) (bridge a p r).right.family
        ((T V).obj.elementsMk U v) ⟨x⟩ ≃
      Fiber (chart a p).atlasOperations V (refinement a p r).right.family
        (V.obj.elementsMk (D U) v) ⟨x⟩ :=
  (labels (prolong (prolong a)) (map p) (map r) U v x).trans
    ((Equiv.subtypeEquiv (twiceLabels C U) (fun _ => Iff.rfl)).trans
      (labels a p r (D U) v x).symm)

theorem bridgeFiber_label (U : Siteᵒᵖ) (v : V.obj.obj (D U)) (x : X.obj.obj (D U))
    (b : Fiber (atlas a p).atlasOperations (T V) (bridge a p r).right.family
      ((T V).obj.elementsMk U v) ⟨x⟩) :
    (labels a p r (D U) v x (bridgeFiber a p r U v x b)).val =
      twiceLabels C U (labels (prolong (prolong a)) (map p) (map r) U v x b).val := by
  simp only [bridgeFiber,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

end Refinement
end Orbifolds.ProlongTensor

import Applications.Orbifolds.ProlongTensor
import Applications.Orbifolds.AtlasBibundle
import Examples.SmoothTorsors

/-! A change of presentation with no atlas map in the reverse direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.ProlongTensor
open CategoryTheory SquareKit SmoothOpenSite SheafGroupoid Bibundle
open Orbifolds.ProlongTensor Orbifolds.QuarterTurn Examples.SmoothTorsors

abbrev base := SmoothClutching.base
abbrev coverMap := SplitSheaf.p nontrivialTorsor.family

theorem no_reverse (s : base ⟶ SplitSheaf.extension nontrivialTorsor.family)
    (e : s ≫ coverMap = 𝟙 _) : False := by
  apply nontrivialTorsor_not_trivializable
  apply (SheafTorsor.trivializable_iff_section _).mpr
  have t := SplitSheaf.tmSub (SplitSheaf.q nontrivialTorsor.family) s
  exact ⟨SplitSheaf.transport (A := SplitSheaf.tySub nontrivialTorsor.family (s ≫ coverMap))
    (by rw [e,SplitSheaf.tySub_id]) t⟩

theorem still_no_reverse (s : T base ⟶ T (SplitSheaf.extension nontrivialTorsor.family))
    (e : s ≫ Orbifolds.ProlongTensor.map coverMap = 𝟙 _) : False :=
  no_reverse _ (reflect _ _ (reflect _ s e))

def silent : SheafActionQuotient.Action group base where
  act _ _ x := x
  one_act _ _ := rfl
  mul_act _ _ _ _ := rfl
  natural _ _ _ := rfl

abbrev ambient := SheafGroupoidCompletion.operations silent (Iso.refl _)
abbrev smallChart := Chart.canonical ambient coverMap coverMap
abbrev bigChart := Chart.canonical ambient (𝟙 base) (𝟙 base)
abbrev forward := atlasBibundle smallChart bigChart coverMap (Category.comp_id _)

theorem principal : LeftPrincipal forward :=
  atlas_leftPrincipal_of_sourceCover _ _ _ _

abbrev reverse := opposite forward principal

theorem reverse_principal : LeftPrincipal reverse :=
  opposite_leftPrincipal _ _

theorem stabilizer :
    Orbifolds.ProlongTensor.map (constantSection point quarterTurn) ≠
      Orbifolds.ProlongTensor.map (constantSection point (1 : C4)) := by
  intro e
  exact nonidentity_loop (congrArg SheafTorsor.regularArrow (detects _ _ (detects _ _ e)))

theorem covered :
    Presheaf.IsLocallySurjective topology
      (Orbifolds.ProlongTensor.map reverse.right.toAction.projection).hom ∧
    Presheaf.IsLocallySurjective topology
      (Orbifolds.ProlongTensor.map (Bundle.BalancedProduct.anchor reverse.right)).hom :=
  both reverse reverse_principal

theorem tested :
    IsTensor forward.right reverse.right reverse.left
      (Orbifolds.ProlongTensor.map (evaluationRaw forward principal)) :=
  opposite_tensor forward principal

/-- Use the connector itself as the quotient map in the inverse calculation. -/
def inverseComparison := comparison forward.right reverse.right reverse.left _ tested

open SheafGroupoid.Bundle

variable {X : Sheaf topology Type}

theorem reverse_on_bundles (P : Principal bigChart.atlasOperations X) :
    IsTensor P reverse.right reverse.left (quotient P reverse.right reverse.left) :=
  preserved _ _ _

theorem forward_on_bundles (P : Principal smallChart.atlasOperations X) :
    IsTensor P forward.right forward.left (quotient P forward.right forward.left) :=
  preserved _ _ _

def roundtrip (P : Principal smallChart.atlasOperations X) :=
  Orbifolds.ProlongTensor.cancel forward principal P

open EuclideanOpen
def origin : point ⟶ base :=
  topology.yoneda.map (ordinaryPoint SmoothClutching.line ((fullPoints 1).symm 0)) ≫
    SmoothClutching.left

def rotation (g : C4) : point ⟶ ambient.arrows :=
  SheafRelation.lift (constantSection point g) origin

local notation "Tmap" => Orbifolds.ProlongTensor.map

theorem loops (g : C4) :
    Tmap (rotation g) ≫ Tmap ambient.source = Tmap origin ∧
    Tmap (rotation g) ≫ Tmap ambient.target = Tmap origin := ⟨rfl,rfl⟩

theorem distinct : Tmap (rotation quarterTurn) ≠ Tmap (rotation 1) := by
  intro e
  exact stabilizer (congrArg (fun k => k ≫ Tmap
    (SheafRelation.fst (locallyConstantGroupSheaf C4) base)) e)

theorem same_base :
    BalancedProduct.anchor reverse.right ≫ coverMap = reverse.right.toAction.projection := by
  have e : bigChart.source = bigChart.target := by
    rw [← Category.comp_id bigChart.source, ← Category.comp_id bigChart.target,
      ← bigChart.assembly_source,← bigChart.assembly_target]
    rfl
  ext U z
  rcases z with ⟨⟨x,y⟩,p⟩
  have s := congrArg Prod.fst p.property
  have t := congrArg Prod.snd p.property
  change bigChart.source.hom.app U p.val = x at s
  change bigChart.target.hom.app U p.val = coverMap.hom.app U y at t
  rw [e] at s
  exact t.symm.trans s

theorem no_global (s : T base ⟶ T (BalancedProduct.total reverse.right))
    (h : s ≫ Orbifolds.ProlongTensor.map reverse.right.toAction.projection = 𝟙 _) : False := by
  apply still_no_reverse (s ≫ Orbifolds.ProlongTensor.map (BalancedProduct.anchor reverse.right))
  rw [Category.assoc]
  change s ≫ Orbifolds.ProlongTensor.map (BalancedProduct.anchor reverse.right ≫ coverMap) = _
  rw [same_base]
  exact h

open BalancedProduct

def diagonal (G : Operations topology) [G.Laws] :
    G.objects ⟶ BalancedProduct.total (Bibundle.identity G).right := ⟨{
  app U := ↾fun x => ⟨(x,x), identityFiber (𝟙 (⟨x⟩ : G.Section U))⟩
  naturality U V f := by
    ext x
    exact congrArg (fun t => Sigma.mk (G.objects.obj.map f x,G.objects.obj.map f x) t)
      ((identityFiber_natural f (𝟙 (⟨x⟩ : G.Section U))).trans
        (congrArg identityFiber ((G.sectionRestriction f).map_id _))).symm }⟩

theorem first_projection {G H : Operations topology} [G.Laws] [H.Laws]
    (B : Bibundle G H) (hb : LeftPrincipal B) :
    evaluationRaw B hb ≫ (Bibundle.identity G).right.toAction.projection =
      ordinarySecond B.right (opposite B hb).right ≫ B.right.toAction.projection := by
  ext U z
  rcases z with ⟨⟨⟨x,k⟩,p⟩,⟨⟨⟨k',y⟩,q⟩,e⟩⟩
  change k' = k at e
  subst k'
  rfl

theorem local_pairs :
    Presheaf.IsLocallySurjective topology (Tmap (evaluationRaw reverse reverse_principal)).hom := by
  rw [← inverse_pair]
  exact (Sheaf.isLocallySurjective_iff_epi _).mpr inferInstance

theorem no_pair (s : T base ⟶ T (ordinarySource reverse.right
    (opposite reverse reverse_principal).right))
    (e : s ≫ Tmap (evaluationRaw reverse reverse_principal) = Tmap (diagonal bigChart.atlasOperations)) :
    False := by
  apply no_global (s ≫ Tmap (ordinarySecond reverse.right (opposite reverse reverse_principal).right))
  have a := congrArg (fun k => Tmap k) (first_projection reverse reverse_principal)
  rw [Category.assoc]
  exact (congrArg (fun k => s ≫ k) a.symm).trans
    (show s ≫ Tmap (evaluationRaw reverse reverse_principal) ≫
      Tmap (Bibundle.identity bigChart.atlasOperations).right.toAction.projection = _ by
        rw [← Category.assoc,e]
        rfl)

def loopAt (U : SmoothPresentationSite.Siteᵒᵖ) (x : base.obj.obj (D U))
    (g : (locallyConstantGroupSheaf C4).obj.obj (D U)) :
    (T (BalancedProduct.total (Bibundle.identity bigChart.atlasOperations).right)).obj.obj U :=
  ⟨(x,x),(labels silent (𝟙 base) (𝟙 base) (D U) x x).symm ⟨g,rfl⟩⟩

def throughTensor :=
  Orbifolds.ProlongTensor.comparison reverse.right (opposite reverse reverse_principal).right
    (opposite reverse reverse_principal).left _ (opposite_tensor reverse reverse_principal)

theorem survives :
    ∃ (U : SmoothPresentationSite.Siteᵒᵖ) (z : (T point).obj.obj U),
    let x := (Tmap origin).hom.app U z
    let label := fun g : C4 => (Tmap (constantSection point g)).hom.app U z
    throughTensor.hom.hom.app U (loopAt U x (label quarterTurn)) ≠
      throughTensor.hom.hom.app U (loopAt U x (label 1)) := by
  by_contra! e
  apply stabilizer
  ext U z
  let x := (Tmap origin).hom.app U z
  have eq := (ConcreteCategory.bijective_of_isIso (throughTensor.hom.hom.app U)).1 (not_ne_iff.mp (e U z))
  have f := (Sigma.mk.inj eq).2
  have g := (labels silent (𝟙 base) (𝟙 base) (D U) x x).symm.injective (eq_of_heq f)
  exact congrArg Subtype.val g

def forwardFiber (U : SmoothPresentationSite.Siteᵒᵖ)
    (v : (SplitSheaf.extension nontrivialTorsor.family).obj.obj (D U))
    (x : base.obj.obj (D U)) :
    Fiber (Orbifolds.AtlasProbe.atlas silent (𝟙 base)).atlasOperations
      (T (SplitSheaf.extension nontrivialTorsor.family))
      (Orbifolds.AtlasProbe.bridge silent (𝟙 base) coverMap).right.family
      ((T (SplitSheaf.extension nontrivialTorsor.family)).obj.elementsMk U v) ⟨x⟩ ≃
    Fiber bigChart.atlasOperations _ forward.right.family
      ((SplitSheaf.extension nontrivialTorsor.family).obj.elementsMk (D U) v) ⟨x⟩ :=
  bridgeFiber silent (𝟙 base) coverMap U v x

def reverseEvaluation {Y : Sheaf topology Type} (x : Y ⟶ T X)
    (P : Principal bigChart.atlasOperations X) :
    compositionRightBundle (Bundle.reindex P (evaluate x)) reverse.right reverse.left ≅
      Bundle.reindex (compositionRightBundle P reverse.right reverse.left) (evaluate x) :=
  evaluatedTensor P reverse.right reverse.left x

end Examples.ProlongTensor

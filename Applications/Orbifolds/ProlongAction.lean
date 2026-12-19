import Applications.Orbifolds.ThickDescent

/-! Sectionwise action and principality at two independent dual stages. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProlongAction
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongGroupoid ProlongTensor
open SmoothPresentationSite SheafGroupoid.Bundle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "Op" => Operations SmoothOpenSite.topology
local notation "J" => SmoothOpenSite.topology
abbrev stage (U : Siteᵒᵖ) := (sectionParameter J).obj U.unop
variable {G K : Op} [G.Laws] [K.Laws] {U V : Siteᵒᵖ} {X Y : Sh}

def lower : (stage U ⟶ T X) ≃ (stage (D U) ⟶ X) :=
  (sectionEquiv (U := U) (F := T X)).trans (sectionEquiv (U := D U) (F := X)).symm

theorem lower_map (f : stage U ⟶ T X) (k : X ⟶ Y) :
    lower (f ≫ map k) = lower f ≫ k := by
  apply sectionEquiv.injective
  change sectionEquiv ((sectionEquiv (U := D U) (F := Y)).symm _) = _
  rw [Equiv.apply_symm_apply, sectionEquiv_comp (U := D U) _ k]
  exact congrArg (k.hom.app (D U)) ((sectionEquiv (U := D U) (F := X)).apply_symm_apply (sectionEquiv (U := U) (F := T X) f)).symm

abbrev up (m : (prolonged G).Section U) : G.Section (D U) := ⟨m.val⟩

def arrows (m n : (prolonged G).Section U) :
    (m ⟶ n) ≃ (up m ⟶ up n) :=
  ((prolonged G).sectionArrowEquiv m n).trans (G.sectionArrowEquiv (up m) (up n)).symm

theorem read_arrow {m n : (prolonged G).Section U} (f : m ⟶ n) :
    (arrows m n f).map = lower f.map := rfl

theorem ident (m : (prolonged G).Section U) : arrows m m (𝟙 m) = 𝟙 (up m) := by
  apply Operations.Arrow.ext
  rw [read_arrow]
  change lower ((m.represent _).map ≫ map G.unit) = ((up m).represent _).map ≫ G.unit
  rw [lower_map]
  exact congrArg (fun t => (sectionEquiv (U := D U) (F := G.objects)).symm t ≫ G.unit) ((sectionEquiv (U := U) (F := T G.objects)).apply_symm_apply m.val)

theorem mult {m n k : (prolonged G).Section U} (f : m ⟶ n) (g : n ⟶ k) :
    arrows m k (f ≫ g) = arrows m n f ≫ arrows n k g := by
  apply Operations.Arrow.ext
  rw [read_arrow]
  let l := pullback.lift f.map g.map (f.target.trans g.source.symm)
  change lower (l ≫ pair G ≫ map G.comp) =
    pullback.lift (arrows m n f).map (arrows n k g).map _ ≫ G.comp
  rw [← Category.assoc,lower_map]
  congr 1
  apply pullback.hom_ext
  · rw [← lower_map,Category.assoc,pair_fst,pullback.lift_fst,read_arrow]
    unfold l
    erw [pullback.lift_fst]
  · rw [← lower_map,Category.assoc,pair_snd,pullback.lift_snd,read_arrow]
    unfold l
    erw [pullback.lift_snd]


abbrev dd := dualStages ⋙ dualStages

theorem lower_restrict (f : stage U ⟶ T X) (k : U ⟶ V) :
    lower ((sectionParameter J).map k.unop ≫ f) = (sectionParameter J).map (dd.map k).unop ≫ lower f := by
  apply (sectionEquiv (U := D V) (F := X)).injective
  change sectionEquiv ((sectionEquiv (U := D V) (F := X)).symm _) = _
  rw [Equiv.apply_symm_apply,sectionEquiv_naturality,sectionEquiv_naturality]
  exact congrArg (X.obj.map (dd.map k)) ((sectionEquiv (U := D U) (F := X)).apply_symm_apply
    (sectionEquiv (U := U) (F := T X) f)).symm

theorem restrict {m n : (prolonged G).Section U} (f : m ⟶ n) (k : U ⟶ V) :
    arrows _ _ (((prolonged G).sectionRestriction k).map f) =
      (G.sectionRestriction (dd.map k)).map (arrows m n f) := by
  apply Operations.Arrow.ext
  rw [read_arrow]
  change lower (Operations.SectionArrow.restrict (prolonged G) k f).map =
    (Operations.SectionArrow.restrict G (dd.map k) (arrows m n f)).map
  exact (congrArg (lower (U := V) (X := G.arrows))
    (Operations.SectionArrow.restrict_map (prolonged G) k f)).trans
    ((lower_restrict f.map k).trans (Operations.SectionArrow.restrict_map G (dd.map k) (arrows m n f)).symm)

def liftElements (X : Sh) : (T X).obj.Elements ⥤ X.obj.Elements where
  obj x := X.obj.elementsMk (D x.obj) x.val
  map f := ⟨dd.map f.hom,f.map_val⟩
  map_id x := Functor.Elements.hom_ext (dd.map_id x.obj)
  map_comp f g := Functor.Elements.hom_ext (dd.map_comp f.hom g.hom)

def family (P : SplitSheaf.Ty X) : SplitSheaf.Ty (T X) where
  family := liftElements X ⋙ P.family
  isSheaf := (T (SplitSheaf.extension P)).property

def principal (P : Principal G X) : Principal (prolonged G) (T X) where
  family := family P.family
  act x m n g p := P.act ((liftElements X).obj x) (arrows m n g) p
  act_id x m p := by
    dsimp only
    rw [ident]
    exact P.act_id _ _ _
  act_comp x m n k g h p := by
    dsimp only
    rw [mult]
    exact P.act_comp _ _ _ _
  natural {x y} f m n g p := by
    dsimp only
    rw [restrict]
    exact P.natural ((liftElements X).map f) (arrows m n g) p
  principal x m n p q := by
    obtain ⟨g,h,k⟩ := P.principal ((liftElements X).obj x) (up m) (up n) p q
    refine ⟨(arrows n m).symm g,?_,?_⟩
    · dsimp only
      rw [Equiv.apply_symm_apply]
      exact h
    · intro f e
      exact (arrows n m).injective ((k _ e).trans ((arrows n m).apply_symm_apply g).symm)
  isLocallySurjective := ProlongTensor.cover P.toAction.projection

def bibundle (B : Bibundle G K) : Bibundle (prolonged G) (prolonged K) where
  right := principal B.right
  left := {
    act := fun {U m n} g k p => B.left.act (arrows m n g) (up k) p
    identity := by
      intro U m k p
      rw [ident]
      exact B.left.identity (up m) (up k) p
    comp := by
      intro U m n l g h k p
      rw [mult]
      exact B.left.comp (arrows _ _ g) (arrows _ _ h) (up k) p
    natural := by
      intro U V f m n g k p
      dsimp only
      rw [restrict]
      exact B.left.natural (dd.map f) (arrows m n g) (up k) p
    commute := by
      intro U m n g k l h p
      exact B.left.commute (arrows m n g) (arrows k l h) p }


theorem left {B : Bibundle G K} (h : B.LeftPrincipal) : (bibundle B).LeftPrincipal where
  principal m n k p q := by
    obtain ⟨g,hg,u⟩ := h.principal (up m) (up n) (up k) p q
    refine ⟨(arrows m n).symm g,?_,?_⟩
    · change B.left.act (arrows m n ((arrows m n).symm g)) (up k) p = q
      rw [Equiv.apply_symm_apply]
      exact hg
    · intro f e
      exact (arrows m n).injective ((u _ e).trans ((arrows m n).apply_symm_apply g).symm)
  locallySurjective := (both B h).2

def onMap {P Q : Principal G X} (f : P ⟶ Q) : principal P ⟶ principal Q where
  hom := Functor.whiskerLeft (liftElements _) f.hom
  equivariant x m n g p := f.equivariant ((liftElements X).obj x) (arrows m n g) p

def bundles (G : Op) [G.Laws] (X : Sh) : Principal G X ⥤ Principal (prolonged G) (T X) where
  obj := principal
  map := onMap
  map_id _ := rfl
  map_comp _ _ := rfl

def onBridge {B C : Bibundle G K} (f : B ⟶ C) : bibundle B ⟶ bibundle C where
  toMap := onMap f.toMap
  left_equivariant g k p := f.left_equivariant (arrows _ _ g) (up k) p

def bridges (G K : Op) [G.Laws] [K.Laws] : Bibundle G K ⥤ Bibundle (prolonged G) (prolonged K) where
  obj := bibundle
  map := onBridge
  map_id _ := rfl
  map_comp _ _ := rfl

theorem total (B : Bibundle G K) :
    BalancedProduct.total (bibundle B).right = T (BalancedProduct.total B.right) := rfl

open ThickBundles BalancedProduct BalancedFactorization Bibundle

theorem generic_natural (r : Y ⟶ X) :
    r ≫ generic X = generic Y ≫ map (expand r) := by
  apply evaluateEquiv.injective
  change evaluate _ = evaluate _
  rw [generic_read,evaluate_map,show evaluate (generic Y) = 𝟙 _ from evaluateEquiv.apply_symm_apply _, Category.id_comp]

/-- Evaluate on the generic map X → T(HX) after prolonging the entire family. -/
def realize (G : Op) [G.Laws] (X : Sh) :
    Principal G (thick X) ⥤ Principal (prolonged G) X :=
  bundles G (thick X) ⋙ Bundle.restriction (generic X)

variable (P : Principal G X) (B : Bibundle G K)

def raw : ordinarySource (principal P) (bibundle B).right ⟶
    BalancedProduct.total (principal ((tensorComponent B).obj P)) :=
  ProlongTensor.map (balancedMap P B.right B.left)

theorem balanced : IsBalanced (principal P) (bibundle B).right (bibundle B).left (raw P B) := by
  intro x m n g p k q
  exact balancedMap_balancing P B.right B.left ((liftElements _).obj x)
    (arrows _ _ g) p (up k) q

def descend := balancedDesc (principal P) (bibundle B).right (bibundle B).left (raw P B) (balanced P B)

theorem over_base : descend P B ≫ SplitSheaf.p (principal ((tensorComponent B).obj P)).family =
    SplitSheaf.p ((tensorComponent (bibundle B)).obj (principal P)).family := by
  apply (cancel_epi (balancedMap (principal P) (bibundle B).right (bibundle B).left)).mp
  unfold descend
  rw [← Category.assoc,balancedDesc_fac]
  apply Sheaf.hom_ext
  ext U z
  rcases z with ⟨⟨⟨x,m⟩,p⟩,⟨⟨⟨m',k⟩,q⟩,e⟩⟩
  change m' = m at e
  subst m'
  rfl

def comparisonFamily := SplitSheaf.mapOfTotal (descend P B) (over_base P B)


theorem on_pair (x : (T X).obj.Elements) (m : (prolonged G).Section x.obj)
    (p : Fiber _ _ (principal P).family x m) (k : (prolonged K).Section x.obj)
    (q : Fiber _ _ (bibundle B).right.family (atSection m) k) :
    (comparisonFamily P B).app (point _ _ x k)
      (tensorPoint (principal P) (bibundle B).right (bibundle B).left x m p k q) =
    tensorPoint P B.right B.left ((liftElements X).obj x) (up m) p (up k) q := by
  have fac : balancedMap (principal P) (bibundle B).right (bibundle B).left ≫
      SplitSheaf.totalMap (comparisonFamily P B) = raw P B := by
    unfold comparisonFamily descend
    rw [SplitSheaf.totalMap_mapOfTotal,balancedDesc_fac]
  have e := congrArg (fun f : ordinarySource (principal P) (bibundle B).right ⟶
      BalancedProduct.total (principal ((tensorComponent B).obj P)) =>
    f.hom.app x.obj (pairPoint (principal P) (bibundle B).right x m p k q)) fac
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

private theorem cover_surj (V : Principal G X) :
    Presheaf.IsLocallySurjective J (SplitSheaf.p (Bundle.cover V)).hom := inferInstance

/-- Equivariance is local on the base. The pair formula can be applied after
passing to a cover on which the left bundle has a section. -/
def compareTensor : (tensorComponent (bibundle B)).obj (principal P) ⟶
    principal ((tensorComponent B).obj P) where
  hom := comparisonFamily P B
  equivariant y k l g t := by
    have := cover_surj (principal P)
    apply equivariant_of_local_points (cover (principal P))
      ((tensorComponent (bibundle B)).obj (principal P)).toAction
      (principal ((tensorComponent B).obj P)).toAction (comparisonFamily P B) ?_ y g t
    intro z a k l g t
    let m := coverAnchor (principal P) z a
    let p := coverPoint (principal P) z a
    let a' : (cover (principal P)).family.obj z := ⟨⟨(z.val,m.val),p⟩,rfl⟩
    let q := Descent.evaluationEquiv (compositionDatum (principal P) (bibundle B).right
      (bibundle B).left) z a' l t
    have ht : tensorPoint (principal P) (bibundle B).right (bibundle B).left z m p l q = t :=
      Equiv.symm_apply_apply _ t
    rw [← ht]
    erw [← tensorPoint_equivariant (principal P) (bibundle B).right (bibundle B).left z m p g q,
      on_pair,on_pair]
    exact tensorPoint_equivariant P B.right B.left ((liftElements X).obj z) (up m) p (arrows _ _ g) q

def tensorIso := asIso (compareTensor P B)

theorem tensor_natural {P Q : Principal G X} {B C : Bibundle G K} (f : P ⟶ Q) (g : B ⟶ C) :
    TensorMaps.map (onMap f) (onBridge g) ≫ compareTensor Q C =
      compareTensor P B ≫ onMap (TensorMaps.map f g) := by
  apply tensor_bundle_map_ext
  intro x m p k q
  change (comparisonFamily Q C).app _ ((TensorMaps.mapFamily (onMap f) (onBridge g)).app _
    (tensorPoint (principal P) (bibundle B).right (bibundle B).left x m p k q)) =
      (TensorMaps.mapFamily f g).app ((liftElements _).obj _)
        ((comparisonFamily P B).app _ _)
  rw [TensorMaps.mapFamily_tensorPoint,on_pair,on_pair]
  exact (TensorMaps.mapFamily_tensorPoint f g ((liftElements X).obj x) (up m) p (up k) q).symm

end Orbifolds.ProlongAction

import Applications.Orbifolds.ProlongGroupoid
import Applications.Orbifolds.ThickBundles
import SquareKit.SheafGroupoidStack

/-! Descent over the original parameter and descent over the product. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ThickDescent
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid ProlongTensor
open SheafRelation SheafFunction ProlongGroupoid
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "I" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
variable {X Y Z U : Sh}

abbrev H (f : Y ⟶ X) : thick Y ⟶ thick X := parameterMap I (parameterMap I f)

def drop (f : Y ⟶ thick X) := f ≫ snd I _ ≫ snd I X

def graph (f : Y ⟶ thick X) : Y ⟶ thick Y :=
  SheafRelation.lift (f ≫ fst I _) (SheafRelation.lift (f ≫ snd I _ ≫ fst I _) (𝟙 _))

theorem factor (q : Y ⟶ thick X) (u : Y ⟶ thick Z) (f : Z ⟶ X)
    (h : u ≫ H f = q) : graph q ≫ H (drop u) = u := by
  subst q
  rfl

theorem graph_natural (g : U ⟶ Y) (q : Y ⟶ thick X) :
    graph (g ≫ q) ≫ H g = g ≫ graph q := rfl

theorem preserves {A B : Sh} {u : U ⟶ A} {v : U ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    (h : IsPullback u v f g) : IsPullback (H u) (H v) (H f) (H g) := by
  have eq : H u ≫ H f = H v ≫ H g := congrArg H h.w
  refine ⟨⟨eq⟩,⟨PullbackCone.IsLimit.mk _ (fun s =>
    graph (s.fst ≫ H f) ≫ H (h.lift (drop s.fst) (drop s.snd)
      (congrArg drop s.condition))) ?_ ?_ ?_⟩⟩
  · intro s
    rw [Category.assoc]
    change graph _ ≫ H (_ ≫ u) = _
    erw [h.lift_fst]
    exact factor _ _ f rfl
  · intro s
    rw [Category.assoc]
    change graph _ ≫ H (_ ≫ v) = _
    erw [h.lift_snd]
    exact factor _ _ g s.condition.symm
  · intro s m hm hn
    have a : drop m ≫ u = drop s.fst := congrArg drop hm
    have b : drop m ≫ v = drop s.snd := congrArg drop hn
    have e := h.hom_ext (a.trans (h.lift_fst _ _ (congrArg drop s.condition)).symm)
      (b.trans (h.lift_snd _ _ (congrArg drop s.condition)).symm)

    erw [← e]
    exact (factor _ m (u ≫ f) (by change (m ≫ H u) ≫ H f = _;rw [hm])).symm


local notation "Op" => Operations SmoothOpenSite.topology

variable (G : Op) [G.Laws] (f : Y ⟶ X)

abbrev overlap := pullback f f
abbrev first : overlap f ⟶ Y := pullback.fst _ _
abbrev second : overlap f ⟶ Y := pullback.snd _ _
abbrev triple := pullback (second f) (first f)

theorem double_overlap : IsPullback (H (first f)) (H (second f)) (H f) (H f) :=
  preserves (IsPullback.of_hasPullback f f)

theorem triple_overlap :
    IsPullback (H (pullback.fst (second f) (first f))) (H (pullback.snd (second f) (first f)))
      (H (second f)) (H (first f)) := preserves (IsPullback.of_hasPullback _ _)

variable {G f}

abbrev localObj (a : (prolonged G).Object Y) (r : Z ⟶ Y) :=
  a.restrict (prolonged G) r

def labels (a b : (prolonged G).Object Y) (r s : Z ⟶ Y) :
    (localObj a r ⟶ localObj b s) ≃
      ((obj G a).restrict G (H r) ⟶ (obj G b).restrict G (H s)) :=
  (full G Z).homEquiv

theorem triangle (a : (prolonged G).Object Y) (r s t : Z ⟶ Y)
    (u : localObj a r ⟶ localObj a s) (v : localObj a s ⟶ localObj a t)
    (w : localObj a r ⟶ localObj a t) :
    labels a a r s u ≫ labels a a s t v = labels a a r t w ↔ u ≫ v = w := by
  change (evaluation G Z).map u ≫ (evaluation G Z).map v = (evaluation G Z).map w ↔ _
  rw [← Functor.map_comp]
  exact (evaluation G Z).map_injective.eq_iff

private theorem square_iff {C B : Type*} [Category C] [Category B] (E : C ⥤ B) [E.Faithful]
    {a b c d : C} (u : a ⟶ b) (v : b ⟶ d) (r : a ⟶ c) (s : c ⟶ d) :
    E.map u ≫ E.map v = E.map r ≫ E.map s ↔ u ≫ v = r ≫ s := by
  rw [← E.map_comp,← E.map_comp]
  exact E.map_injective.eq_iff

theorem square (a b : (prolonged G).Object Y) (r s : Z ⟶ Y)
    (u : localObj a r ⟶ localObj a s) (v : localObj b r ⟶ localObj b s) (k : a ⟶ b) :
    labels a a r s u ≫ (G.restriction (H s)).map ((evaluation G Y).map k) =
      (G.restriction (H r)).map ((evaluation G Y).map k) ≫ labels b b r s v ↔
    u ≫ ((prolonged G).restriction s).map k = ((prolonged G).restriction r).map k ≫ v := by
  exact square_iff (evaluation G Z) u (((prolonged G).restriction s).map k)
    (((prolonged G).restriction r).map k) v

theorem effective (G : Op) [G.Laws] (f : Y ⟶ X)
    [Presheaf.IsLocallySurjective topology f.hom] :
    ((Bundle.pseudofunctor (prolonged G)).toDescentData (fun _ : Unit => f)).IsEquivalence ∧
    ((Bundle.pseudofunctor G).toDescentData (fun _ : Unit => H f)).IsEquivalence := by
  have := ThickBundles.expand_cover f
  exact ⟨(Pseudofunctor.isStackFor_ofArrows_iff _ _).mp
    (Bundle.Stack.isStackFor_cover f), (Pseudofunctor.isStackFor_ofArrows_iff _ _).mp
      (Bundle.Stack.isStackFor_cover (H f))⟩

open Opposite ThickBundles
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable (G)

def transposition : (prolonged G).pseudofunctor ⟶ objects G where
  app X := (evaluation G X.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro X Y f g h
    obtain rfl := LocallyDiscrete.eq_of_hom h
    have hh : h = 𝟙 f := Subsingleton.elim _ _
    subst h
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext m
    simp
  naturality_id X := by
    cases X
    apply Cat.Hom₂.ext
    ext m
    simp
    exact ((evaluation G _).map_id _).symm
  naturality_comp f g := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    apply Cat.Hom₂.ext
    ext m
    simp
    erw [CategoryTheory.Functor.map_id,Category.id_comp,Category.id_comp]
    rfl

def localComparison : (prolonged G).pseudofunctor ⟶ bundles G :=
  transposition G ≫ regularUnit G

local notation "J" => SheafCover.topology (J := SmoothOpenSite.topology)

theorem comparison_generates : StackLocalGeneration.LocallyGenerating J (localComparison G) := by
  intro A P
  obtain ⟨Y,f,h,m,⟨i⟩⟩ := generates G A P
  let x := (evaluation G Y).objPreimage m
  let u := (evaluation G Y).objObjPreimageIso m
  exact ⟨Y,f,h,x,⟨(Bundle.regularFunctor G).mapIso u ≪≫ i⟩⟩

abbrev thin := Bundle.pseudofunctor (prolonged G)

def compareInto (S : Pseudofunctor (LocallyDiscrete Shᵒᵖ) Cat.{0,1}) [S.IsStack J] :
    (bundles G ⟶ S) ≌ ((prolonged G).pseudofunctor ⟶ S) :=
  StackificationUniversal.universalEquivalence (η := localComparison G)
    (fun X => (full G X).comp (Bundle.regularFullyFaithful G)) (comparison_generates G) S

def fromThick : bundles G ⟶ thin G :=
  (compareInto G (thin G)).inverse.obj (Bundle.unit (prolonged G))

def fromThick_regular : localComparison G ≫ fromThick G ≅ Bundle.unit (prolonged G) :=
  (compareInto G (thin G)).counitIso.app _

namespace Graph
open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {f : Y ⟶ X} {G : Shᵒᵖ ⥤ Cat.{0,1}}
abbrev Thin (G : Shᵒᵖ ⥤ Cat.{0,1}) (f : Y ⟶ X) :=
  (thickening.op ⋙ G).toPseudofunctor'.DescentData (fun _ : Unit => f)
abbrev Thick (G : Shᵒᵖ ⥤ Cat.{0,1}) (f : Y ⟶ X) :=
  G.toPseudofunctor'.DescentData (fun _ : Unit => H f)

variable (A : Thin G f)

def edge (q : Z ⟶ thick X) (r s : Z ⟶ thick Y)
    (hr : r ≫ H f = q) (hs : s ≫ H f = q) :=
  pullHom (F := G.toPseudofunctor') (M₁ := A.obj ()) (M₂ := A.obj ())
    (f₁ := H (drop r)) (f₂ := H (drop s))
    (A.hom (drop q) (drop r) (drop s) (congrArg drop hr) (congrArg drop hs))
    (graph q) r s (factor q r f hr) (factor q s f hs)

theorem edge_self (q : Z ⟶ thick X) (r : Z ⟶ thick Y)
    (hr : r ≫ H f = q) : edge A q r r hr hr = 𝟙 _ := by
  unfold edge
  erw [A.hom_self _ _ (show drop r ≫ f = drop q from congrArg drop hr)]
  unfold pullHom
  erw [CategoryTheory.Functor.map_id,Category.id_comp,← Cat.Hom₂.comp_app,Iso.hom_inv_id,Cat.Hom₂.id_app]

theorem edge_comp (q : Z ⟶ thick X) (r s t : Z ⟶ thick Y)
    (hr : r ≫ H f = q) (hs : s ≫ H f = q) (ht : t ≫ H f = q) :
    edge A q r s hr hs ≫ edge A q s t hs ht = edge A q r t hr ht := by
  unfold edge pullHom
  simp only [Category.assoc]
  erw [← reassoc_of% Cat.Hom₂.comp_app,Iso.inv_hom_id,Cat.Hom₂.id_app,Category.id_comp,
    ← CategoryTheory.Functor.map_comp_assoc]
  erw [A.hom_comp _ _ _ _ (show drop r ≫ f = drop q from congrArg drop hr)
    (show drop s ≫ f = drop q from congrArg drop hs) (show drop t ≫ f = drop q from congrArg drop ht)]

theorem base_change (q : Z ⟶ X) (r s : Z ⟶ Y)
    (hr : r ≫ f = q) (hs : s ≫ f = q) (g : U ⟶ Z) :
    pullHom (F := G.toPseudofunctor') (M₁ := A.obj ()) (M₂ := A.obj ())
      (f₁ := H r) (f₂ := H s)
      (A.hom q r s hr hs) (H g) (H (g ≫ r)) (H (g ≫ s)) rfl rfl =
      A.hom (g ≫ q) (g ≫ r) (g ≫ s) (by rw [Category.assoc,hr]) (by rw [Category.assoc,hs]) :=
  A.pullHom_hom g q (g ≫ q) rfl r s hr hs _ _ rfl rfl

def send : Thick G f where
  obj _ := A.obj ()
  hom _ q _ _ r s hr hs := edge A q r s hr hs
  hom_self _ q _ r hr := edge_self A q r hr
  hom_comp _ q _ _ _ r s t hr hs ht := edge_comp A q r s t hr hs ht
  pullHom_hom _ _ g q q' hq _ _ r s hr hs gr gs er es := by
    subst q' gr gs
    unfold edge
    rw [pullHom_pullHom]
    have e := base_change A (drop q) (drop r) (drop s)
      (congrArg drop hr) (congrArg drop hs) g
    erw [← e,pullHom_pullHom]
    rfl

variable (B : Thick G f)
def restrict : Thin G f where
  obj _ := B.obj ()
  hom _ q _ _ r s hr hs := B.hom (H q) (H r) (H s) (congrArg H hr) (congrArg H hs)
  hom_self _ q _ r hr := B.hom_self _ _ (congrArg H hr)
  hom_comp _ q _ _ _ r s t hr hs ht := B.hom_comp _ _ _ _ (congrArg H hr) (congrArg H hs) (congrArg H ht)
  pullHom_hom _ _ g q q' hq _ _ r s hr hs gr gs er es := by
    subst gr gs
    exact B.pullHom_hom (H g) (H q) (H q') (congrArg H hq) (H r) (H s)
      (congrArg H hr) (congrArg H hs) _ _ rfl rfl

theorem round (q : Z ⟶ X) (r s : Z ⟶ Y) (hr : r ≫ f = q) (hs : s ≫ f = q) :
    (restrict (send A)).hom (i₁ := ()) (i₂ := ()) q r s hr hs = A.hom (i₁ := ()) (i₂ := ()) q r s hr hs :=
  by
    unfold restrict send
    dsimp only
    unfold edge
    have e := base_change A q r s hr hs (drop (𝟙 (thick Z)))
    erw [← e,pullHom_pullHom]
    exact pullHom_id _

theorem back (q : Z ⟶ thick X) (r s : Z ⟶ thick Y)
    (hr : r ≫ H f = q) (hs : s ≫ H f = q) :
    edge (restrict B) q r s hr hs = B.hom (i₁ := ()) (i₂ := ()) q r s hr hs :=
  B.pullHom_hom (graph q) (H (drop q)) q rfl _ _
    (congrArg H (show drop r ≫ f = drop q from congrArg drop hr))
    (congrArg H (show drop s ≫ f = drop q from congrArg drop hs)) r s
    (factor q r f hr) (factor q s f hs)

def forget (G : Shᵒᵖ ⥤ Cat.{0,1}) (f : Y ⟶ X) : Thick G f ⥤ Thin G f where
  obj := restrict
  map φ := {
    hom _ := φ.hom ()
    comm _ q _ _ r s hr hs := φ.comm (H q) (H r) (H s) (congrArg H hr) (congrArg H hs) }

theorem graph_square {V W : Thick G f} (a : (forget G f).obj V ⟶ (forget G f).obj W)
    (q : Z ⟶ thick X) (r s : Z ⟶ thick Y) (hr : r ≫ H f = q) (hs : s ≫ H f = q) :
    (G.map r.op).toFunctor.map (a.hom ()) ≫ W.hom (i₁ := ()) (i₂ := ()) q r s hr hs =
      V.hom (i₁ := ()) (i₂ := ()) q r s hr hs ≫ (G.map s.op).toFunctor.map (a.hom ()) := by
  have h := a.comm (i₁ := ()) (i₂ := ()) (drop q) (drop r) (drop s)
    (congrArg drop hr) (congrArg drop hs)
  rw [← back,← back]
  unfold edge pullHom
  simp only [Category.assoc]
  erw [G.toPseudofunctor'.mapComp'_hom_naturality_assoc,
    ← G.toPseudofunctor'.mapComp'_inv_naturality]
  erw [← CategoryTheory.Functor.map_comp_assoc,← CategoryTheory.Functor.map_comp_assoc,h]
  rfl

instance equiv (G : Shᵒᵖ ⥤ Cat.{0,1}) (f : Y ⟶ X) : (forget G f).IsEquivalence where
  faithful := ⟨by
    intro A B a b e
    exact DescentData.hom_ext (fun _ => congrArg (fun k : (forget G f).obj A ⟶ (forget G f).obj B => DescentData.Hom.hom k ()) e)⟩
  full := ⟨fun a => ⟨{ hom _ := a.hom ()
                       comm _ q _ _ r s hr hs := graph_square a q r s hr hs },rfl⟩⟩
  essSurj := ⟨fun A => ⟨send A,⟨DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Z q i j r s hr hs
    dsimp only [forget]
    erw [round,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
      Category.id_comp,Category.comp_id])⟩⟩⟩

theorem transfer (G : Shᵒᵖ ⥤ Cat.{0,1}) (f : Y ⟶ X)
    [(G.toPseudofunctor'.toDescentData (fun _ : Unit => H f)).IsEquivalence] :
    ((thickening.op ⋙ G).toPseudofunctor'.toDescentData (fun _ : Unit => f)).IsEquivalence := by
  let F := G.toPseudofunctor'.toDescentData (fun _ : Unit => H f) ⋙ forget G f
  let T := (thickening.op ⋙ G).toPseudofunctor'.toDescentData (fun _ : Unit => f)
  let i : F ≅ T := NatIso.ofComponents (fun x =>
    DescentData.isoMk (fun _ => Iso.refl _) (by
      intro Z q i j r s hr hs
      erw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
        Category.id_comp,Category.comp_id]
      rfl)) (by
        intro x y k
        apply DescentData.hom_ext
        intro i
        dsimp [F,T,forget]
        simp
        rfl)
  exact CategoryTheory.Functor.isEquivalence_of_iso i
end Graph

theorem cover_stack (f : Y ⟶ X) [Presheaf.IsLocallySurjective topology f.hom] :
    (bundles G).IsStackFor (Presieve.ofArrows _ (fun _ : Unit => f)) := by
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  let := (effective G f).2
  exact Graph.transfer (Bundle.functor G) f

instance prestack : (bundles G).IsPrestack J where
  isSheaf {S} M N := by
    apply Presheaf.IsSheaf.of_le (SheafCover.over_topology_le S)
    rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_coverage]
    rintro X R ⟨Y, f, rfl, hf⟩
    rw [Presieve.isSheafFor_iff_generate]
    apply Pseudofunctor.IsPrestackFor.isSheafFor'
    rw [Sieve.overEquiv_generate, ← Sieve.arrows_generate_map_eq_functorPushforward,
      Sieve.generate_sieve]
    simp only [Presieve.map_singleton]
    rw [← Presieve.ofArrows_pUnit.{0}]
    apply (Pseudofunctor.IsPrestackFor_generate_iff _ _).mpr
    exact (cover_stack G f.left).isPrestackFor

instance stack : (bundles G).IsStack J := by
  apply Pseudofunctor.IsStack.of_isStackFor
  rintro X R ⟨Y, f, hf, hR⟩
  apply Pseudofunctor.IsStackFor.of_le (bundles G) (cover_stack G f) («J» := J)
  · exact ⟨Y, f, hf, Sieve.ofArrows_mk _ _ ()⟩
  · intro Z g hg
    cases hg
    exact hR

def toThick : thin G ⟶ bundles G :=
  (Bundle.universalEquivalence (prolonged G) (bundles G)).inverse.obj (localComparison G)

def toThick_regular : Bundle.unit (prolonged G) ≫ toThick G ≅ localComparison G :=
  (Bundle.universalEquivalence (prolonged G) (bundles G)).counitIso.app _

open Bicategory

def recoverThin : toThick G ≫ fromThick G ≅ 𝟙 (thin G) :=
  (Bundle.universalEquivalence (prolonged G) (thin G)).fullyFaithfulFunctor.preimageIso
    ((associator (Bundle.unit (prolonged G)) (toThick G) (fromThick G)).symm ≪≫
      whiskerRightIso (toThick_regular G) (fromThick G) ≪≫ fromThick_regular G ≪≫
      (rightUnitor (Bundle.unit (prolonged G))).symm)

def recoverThick : fromThick G ≫ toThick G ≅ 𝟙 (bundles G) :=
  (compareInto G (bundles G)).fullyFaithfulFunctor.preimageIso
    ((associator (localComparison G) (fromThick G) (toThick G)).symm ≪≫
      whiskerRightIso (fromThick_regular G) (toThick G) ≪≫ toThick_regular G ≪≫
      (rightUnitor (localComparison G)).symm)

def comparison (X : Sh) : Bundle.Principal (prolonged G) X ≌ Bundle.Principal G (thick X) :=
  CategoryTheory.Equivalence.mk
    (StackDescentTransformation.component (toThick G) X)
    (StackDescentTransformation.component (fromThick G) X)
    (Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (thin G)
      (thin G) (.mk (op X))).mapIso (recoverThin G).symm))
    (Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (bundles G)
      (bundles G) (.mk (op X))).mapIso (recoverThick G)))

def comparison_regular (X : Sh) :
    Bundle.regularFunctor (prolonged G) ⋙ (comparison G X).functor ≅
      ProlongGroupoid.evaluation G X ⋙ Bundle.regularFunctor G :=
  Cat.Hom.toNatIso ((PseudofunctorCoherence.evaluation (prolonged G).pseudofunctor
    (bundles G) (.mk (op X))).mapIso (toThick_regular G))


section Tensor
open Bundle Bibundle
variable {G} {K : Op} [K.Laws] (B : Bibundle G K)

/-- Transport the actual balanced tensor functor across the two comparisons. -/
def transport (X : Sh) : Principal (prolonged G) X ⥤ Principal (prolonged K) X :=
  (comparison G X).functor ⋙ tensorComponent B ⋙ (comparison K X).inverse

def tensorComparison (X : Sh) :
    transport B X ⋙ (comparison K X).functor ≅ (comparison G X).functor ⋙ tensorComponent B :=
  Functor.isoWhiskerLeft ((comparison G X).functor ⋙ tensorComponent B)
    (comparison K X).counitIso

def transportMap {B B' : Bibundle G K} (g : B ⟶ B') (X : Sh) :
    transport B X ⟶ transport B' X :=
  Functor.whiskerLeft (comparison G X).functor
    (Functor.whiskerRight (TensorMaps.tensorNatTrans g) (comparison K X).inverse)

theorem tensor_transformation {B B' : Bibundle G K} (g : B ⟶ B')
    (P : Principal (prolonged G) X) :
    (comparison K X).functor.map ((transportMap g X).app P) ≫
        (tensorComparison B' X).hom.app P =
      (tensorComparison B X).hom.app P ≫
        (TensorMaps.tensorNatTrans g).app ((comparison G X).functor.obj P) :=
  (comparison K X).counitIso.hom.naturality _

def unitTensor (P : Principal (prolonged G) X) :
    (transport (Bibundle.identity G) X).obj P ≅ P :=
  (comparison G X).inverse.mapIso
    (TensorCoherence.rightUnitor ((comparison G X).functor.obj P)) ≪≫
    (comparison G X).unitIso.symm.app P

def cancellation (h : LeftPrincipal B) (P : Principal (prolonged G) X) :
    (transport (opposite B h) X).obj ((transport B X).obj P) ≅ P :=
  let Q := (comparison G X).functor.obj P
  (comparison G X).inverse.mapIso (
    (tensorComponent (opposite B h)).mapIso ((tensorComparison B X).app P) ≪≫
    TensorCoherence.associator Q B (opposite B h) ≪≫
    asIso (TensorMaps.map (Bundle.Map.ident Q) (Bibundle.evaluation B h)) ≪≫
    TensorCoherence.rightUnitor Q) ≪≫ (comparison G X).unitIso.symm.app P


def parameterComparison (r : Y ⟶ X) (P : Principal (prolonged G) X) :
    (transport B Y).obj (Bundle.reindex P r) ≅ Bundle.reindex ((transport B X).obj P) r :=
  let Q := (comparison G X).functor.obj P
  let e := (StackDescentTransformation.comparison (toThick G) r).app P
  let u := (tensorComponent B).mapIso e ≪≫ (tensorBaseChange B (H r)).app Q
  (comparison K Y).inverse.mapIso u ≪≫
    (StackDescentTransformation.comparison (fromThick K) r).app ((tensorComponent B).obj Q)

def onInput (V : Principal G (thick X)) :
    (transport B X).obj ((comparison G X).inverse.obj V) ≅
      (comparison K X).inverse.obj ((tensorComponent B).obj V) :=
  (comparison K X).inverse.mapIso ((tensorComponent B).mapIso ((comparison G X).counitIso.app V))

end Tensor
end Orbifolds.ThickDescent

import SquareKit.SheafDisplayFamilyDescent
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Sites.Equivalence

/-! # Open covers as covers of sheaf displays

The native open site is retained. A pointwise open cover supplies the local
surjectivity needed by all-map display descent.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
noncomputable section
universe u
namespace SquareKit.SheafOpenCoverDescent
variable {X : Type u} [TopologicalSpace X]
abbrev J := Opens.grothendieckTopology X
instance opensSubcanonical : (J (X := X)).Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro U V S hS t ht
  have hVU : V ≤ U := by
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hS x hx
    exact (t f hf).le hxW
  refine ⟨homOfLE hVU, ?_, ?_⟩
  · intro W f hf
    change (_ : W ⟶ U) = _
    exact Subsingleton.elim _ _
  · intro y hy
    change (_ : V ⟶ U) = _
    exact Subsingleton.elim _ _

def openSheaf (U : Opens X) : Sheaf (J (X := X)) (Type u) :=
  ((J (X := X)).uliftYoneda.{u}).obj U

def inclusion {U V : Opens X} (h : U ≤ V) : openSheaf U ⟶ openSheaf V :=
  ((J (X := X)).uliftYoneda.{u}).map (homOfLE h)

theorem cover_joint {I : Type u} (U : I → Opens X) (V : Opens X)
    (h : ∀ i, U i ≤ V) (cover : ∀ x ∈ V, ∃ i, x ∈ U i) :
    SquareKit.SheafFamilyCover.JointlyLocallySurjective (fun i => inclusion (h i)) := by
  intro W s x hx
  obtain ⟨i, hi⟩ := cover x (s.down.le hx)
  refine ⟨W ⊓ U i, homOfLE inf_le_left, ?_, ⟨hx, hi⟩⟩
  refine ⟨i, ⟨homOfLE inf_le_right⟩, ?_⟩
  change (_ : ULift (W ⊓ U i ⟶ V)) = _
  exact Subsingleton.elim _ _

def openCoverRecovery {I : Type u} (U : I → Opens X) (V : Opens X)
    (h : ∀ i, U i ≤ V) (cover : ∀ x ∈ V, ∃ i, x ∈ U i) :=
  SquareKit.SheafDisplayFamilyDescent.overEquivalence
    (fun i => inclusion (h i)) (cover_joint U V h cover)

def twoOpenRecovery (U V : Opens X) :=
  openCoverRecovery (fun b : ULift.{u} Bool => if b.down then U else V) (U ⊔ V)
    (fun b => by rcases b with ⟨b⟩; cases b <;> simp)
    (by intro x hx; rcases hx with hx | hx
        · exact ⟨⟨true⟩, hx⟩
        · exact ⟨⟨false⟩, hx⟩)

theorem allMaps_recovered {I : Type u} (U : I → Opens X) (V : Opens X)
    (h : ∀ i, U i ≤ V) (cover : ∀ x ∈ V, ∃ i, x ∈ U i)
    (A B : Over (openSheaf V))
    (f : (openCoverRecovery U V h cover).functor.obj A ⟶
      (openCoverRecovery U V h cover).functor.obj B) :
    ∃! g : A ⟶ B, (openCoverRecovery U V h cover).functor.map g = f := by
  let F := (openCoverRecovery U V h cover).functor
  refine ⟨F.preimage f, F.map_preimage f, ?_⟩
  intro g hg
  apply F.map_injective
  exact hg.trans (F.map_preimage f).symm

section NativeOpenSite
variable (U : Opens X)

/-- The image of an open of the subspace is an open of the original space. -/
abbrev imageFunctor : Opens U ⥤ Opens X :=
  (show Topology.IsOpenEmbedding (Opens.inclusion' (X := TopCat.of X) U) from Opens.isOpenEmbedding (X := TopCat.of X) U).functor

theorem image_le (V : Opens U) : (imageFunctor U).obj V ≤ U := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

abbrev OpenElements := ElementSite.Site (openSheaf U).obj

instance (A B : OpenElements U) : Subsingleton (A ⟶ B) := by
  constructor
  intro f g
  apply Quiver.Hom.unop_inj
  apply Functor.Elements.hom_ext
  exact Subsingleton.elim _ _

/-- Native subspace opens as elements of the represented open sheaf. -/
def toElements : Opens U ⥤ OpenElements U where
  obj V := ElementSite.point (openSheaf U).obj ((imageFunctor U).obj V)
    ⟨homOfLE (image_le U V)⟩
  map i := (Functor.Elements.homMk ((imageFunctor U).map i).op (by
    change (_ : ULift (_ ⟶ U)) = _; exact Subsingleton.elim _ _)).op

/-- The inverse forgets the open's inclusion witness and takes its preimage. -/
def fromElements : OpenElements U ⥤ Opens U :=
  ElementSite.projection (openSheaf U).obj ⋙ Opens.map (Opens.inclusion' (X := TopCat.of X) U)

def nativeUnit : 𝟭 (Opens U) ≅ toElements U ⋙ fromElements U :=
  NatIso.ofComponents (fun V => eqToIso (by
    apply Opens.ext
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      have hxy : y = x := Subtype.ext he
      exact hxy ▸ hy)) (by intros; apply Subsingleton.elim)

def nativeCounit : fromElements U ⋙ toElements U ≅ 𝟭 (OpenElements U) :=
  NatIso.ofComponents (fun V => {
    hom := (Functor.Elements.homMk (homOfLE (by
      rintro x ⟨y, hy, rfl⟩
      exact hy)).op (by change (_ : ULift (_ ⟶ U)) = _; exact Subsingleton.elim _ _)).op
    inv := (Functor.Elements.homMk (homOfLE (by
      intro x hx
      exact ⟨⟨x, V.unop.val.down.le hx⟩, hx, rfl⟩)).op
      (by change (_ : ULift (_ ⟶ U)) = _; exact Subsingleton.elim _ _)).op
    hom_inv_id := Subsingleton.elim _ _
    inv_hom_id := Subsingleton.elim _ _ }) (by intros; apply Subsingleton.elim)

/-- The actual open-subspace site and the site of the open display have the
same objects and restriction arrows up to natural isomorphism. -/
def nativeSiteEquivalence : Opens U ≌ OpenElements U :=
  CategoryTheory.Equivalence.mk (toElements U) (fromElements U)
    (nativeUnit U) (nativeCounit U)

instance native_to_cocontinuous : (toElements U).IsCocontinuous
    (Opens.grothendieckTopology U)
    (ElementSite.topology (openSheaf U).obj (J (X := X))) where
  cover_lift := by
    intro V S hs x hx
    obtain ⟨W, i, ⟨y, hy, hi⟩, hxW⟩ := hs x.val ⟨x, hx, rfl⟩
    let A := ElementSite.point (openSheaf U).obj W y
    let f : A ⟶ (toElements U).obj V := (Functor.Elements.homMk i.op hy).op
    let g : (fromElements U).obj A ⟶ V :=
      (fromElements U).map f ≫ (nativeUnit U).inv.app V
    refine ⟨(fromElements U).obj A, g, ?_, hxW⟩
    have hh := S.downward_closed hi ((nativeCounit U).hom.app A)
    change S ((toElements U).map g)
    convert hh using 1 <;> rfl

instance native_from_cocontinuous : (fromElements U).IsCocontinuous
    (ElementSite.topology (openSheaf U).obj (J (X := X)))
    (Opens.grothendieckTopology U) where
  cover_lift := by
    intro V S hs x hx
    let xu : U := ⟨x, V.unop.val.down.le hx⟩
    obtain ⟨W, i, hi, hxW⟩ := hs xu hx
    let f : (toElements U).obj W ⟶ V :=
      (toElements U).map i ≫ (nativeCounit U).hom.app V
    refine ⟨(imageFunctor U).obj W, (ElementSite.projection _).map f, ?_,
      ⟨xu, hxW, rfl⟩⟩
    refine ⟨((toElements U).obj W).unop.val, f.unop.map_val, ?_⟩
    change S ((fromElements U).map _)
    have hh := S.downward_closed hi ((nativeUnit U).inv.app W)
    convert hh using 1 <;> rfl

instance native_dense : (nativeSiteEquivalence U).inverse.IsDenseSubsite
    (ElementSite.topology (openSheaf U).obj (J (X := X)))
    (Opens.grothendieckTopology U) := by
  let : (nativeSiteEquivalence U).functor.IsCocontinuous
      (Opens.grothendieckTopology U) (ElementSite.topology (openSheaf U).obj J) :=
    native_to_cocontinuous U
  let : (nativeSiteEquivalence U).inverse.IsCocontinuous
      (ElementSite.topology (openSheaf U).obj J) (Opens.grothendieckTopology U) :=
    native_from_cocontinuous U
  exact CategoryTheory.Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _
    (nativeSiteEquivalence U)

/-- Native sheaves on the open subspace are precisely sheaves on its element
site; both directions use the actual open-cover topologies. -/
def nativeSheafEquivalence :
    TopCat.Sheaf (Type u) (TopCat.of U) ≌ SheafSlice.ElementSheaves (openSheaf U) :=
  (nativeSiteEquivalence U).sheafCongr (Opens.grothendieckTopology U)
    (ElementSite.topology (openSheaf U).obj (J (X := X))) (Type u)

/-- Open-subspace sheaves and fixed-site displays over the represented open.
This bridge retains all natural maps; it introduces no scalar extension. -/
def nativeDisplayEquivalence :
    TopCat.Sheaf (Type u) (TopCat.of U) ≌ Over (openSheaf U) :=
  (nativeSheafEquivalence U).trans (SheafSlice.equivalence (openSheaf U)).symm

/-- Open-cover display descent starts with an actual sheaf on the covered
subspace. The descent objects still use the fixed ambient site. -/
def nativeCoverRecovery {I : Type u} (V : I → Opens X)
    (h : ∀ i, V i ≤ U) (cover : ∀ x ∈ U, ∃ i, x ∈ V i) :=
  (nativeDisplayEquivalence U).trans (openCoverRecovery V U h cover)

theorem native_allMaps_recovered {I : Type u} (V : I → Opens X)
    (h : ∀ i, V i ≤ U) (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (A B : TopCat.Sheaf (Type u) (TopCat.of U))
    (f : (nativeCoverRecovery U V h cover).functor.obj A ⟶
      (nativeCoverRecovery U V h cover).functor.obj B) :
    ∃! g : A ⟶ B, (nativeCoverRecovery U V h cover).functor.map g = f := by
  let F := (nativeCoverRecovery U V h cover).functor
  refine ⟨F.preimage f, F.map_preimage f, ?_⟩
  intro g hg
  apply F.map_injective
  exact hg.trans (F.map_preimage f).symm

end NativeOpenSite

section NativeRestriction
variable (A : Sheaf (J (X := X)) (Type u)) (U : Opens X)

/-- Restriction of a global sheaf to the actual native open site. -/
def nativeRestriction : TopCat.Sheaf (Type u) (TopCat.of U) :=
  ⟨(imageFunctor U).op ⋙ A.obj,
    TopCat.Presheaf.isSheaf_of_isOpenEmbedding (Opens.isOpenEmbedding (X := TopCat.of X) U) A.property⟩

def restrictionDisplay : Over (openSheaf U) :=
  (nativeDisplayEquivalence U).functor.obj (nativeRestriction A U)

/-- The displayed section retains its open-inclusion witness and the native
section on the image of the preimage open. -/
def restrictionSectionEquiv (W : Opens X) :
    (restrictionDisplay A U).left.obj.obj (op W) ≃
      ((openSheaf U).obj.obj (op W) ×
        A.obj.obj (op ((imageFunctor U).obj ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).obj W)))) where
  toFun s := (s.1, s.2)
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def restrictionBack (W : Opens X) (h : (openSheaf U).obj.obj (op W)) :
    W ⟶ (imageFunctor U).obj ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).obj W) :=
  homOfLE (by intro x hx; exact ⟨⟨x, h.down.le hx⟩, hx, rfl⟩)

/-- Forget the represented-open witness using the proved supported-open
restriction inverse, recovering a section of the original global sheaf. -/
def restrictionProjection : (restrictionDisplay A U).left ⟶ A where
  hom := {
    app W := TypeCat.ofHom fun s => A.obj.map (restrictionBack U W.unop s.1).op s.2
    naturality W V f := by
      apply ConcreteCategory.hom_ext
      intro s
      change A.obj.map _ (A.obj.map _ s.2) = A.obj.map _ (A.obj.map _ s.2)
      rw [← A.obj.map_comp_apply, ← A.obj.map_comp_apply]
      congr 1 }

/-- A section over the represented open and a global-sheaf map determine a
unique map to the displayed native restriction. -/
def restrictionLift {H : Sheaf (J (X := X)) (Type u)} (k : H ⟶ openSheaf U) (l : H ⟶ A) :
    H ⟶ (restrictionDisplay A U).left where
  hom := {
    app W := TypeCat.ofHom fun s => ⟨k.hom.app W s,
      A.obj.map ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app W.unop).op
        (l.hom.app W s)⟩
    naturality W V f := by
      apply ConcreteCategory.hom_ext
      intro s
      apply Sigma.ext
      · exact NatTrans.naturality_apply k.hom f s
      · apply heq_of_eq
        change A.obj.map _ (l.hom.app V (H.obj.map f s)) = A.obj.map _ (A.obj.map _ (l.hom.app W s))
        rw [NatTrans.naturality_apply l.hom f s, ← A.obj.map_comp_apply, ← A.obj.map_comp_apply]
        congr 1 }

@[simp] theorem restrictionLift_display {H : Sheaf (J (X := X)) (Type u)}
    (k : H ⟶ openSheaf U) (l : H ⟶ A) :
    restrictionLift A U k l ≫ (restrictionDisplay A U).hom = k := by
  ext W s
  rfl

@[simp] theorem restrictionLift_projection {H : Sheaf (J (X := X)) (Type u)}
    (k : H ⟶ openSheaf U) (l : H ⟶ A) :
    restrictionLift A U k l ≫ restrictionProjection A U = l := by
  ext W s
  change A.obj.map _ (A.obj.map _ (l.hom.app W s)) = l.hom.app W s
  rw [← A.obj.map_comp_apply]
  change A.obj.map (𝟙 W) (l.hom.app W s) = l.hom.app W s
  rw [A.obj.map_id]
  rfl

@[simp] theorem restrictionLift_recovery :
    restrictionLift A U (restrictionDisplay A U).hom (restrictionProjection A U) =
      𝟙 (restrictionDisplay A U).left := by
  ext W s
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    change A.obj.map _ (A.obj.map _ s.2) = s.2
    rw [← A.obj.map_comp_apply]
    change A.obj.map (𝟙 _) s.2 = s.2
    rw [A.obj.map_id]
    rfl

theorem restrictionLift_comp {H K : Sheaf (J (X := X)) (Type u)}
    (f : K ⟶ H) (k : H ⟶ openSheaf U) (l : H ⟶ A) :
    f ≫ restrictionLift A U k l = restrictionLift A U (f ≫ k) (f ≫ l) := by
  ext W s
  rfl

/-- The displayed native restriction is the product with the represented
open in the ambient sheaf category, proved by its actual section maps. -/
def restrictionIsProduct : Limits.IsLimit
    (Limits.BinaryFan.mk (restrictionDisplay A U).hom (restrictionProjection A U)) :=
  Limits.BinaryFan.isLimitMk (fun s => restrictionLift A U s.fst s.snd)
    (fun s => restrictionLift_display A U s.fst s.snd)
    (fun s => restrictionLift_projection A U s.fst s.snd) (by
      intro s m h₁ h₂
      calc
        m = m ≫ restrictionLift A U (restrictionDisplay A U).hom (restrictionProjection A U) := by
          rw [restrictionLift_recovery, Category.comp_id]
        _ = restrictionLift A U (m ≫ (restrictionDisplay A U).hom) (m ≫ restrictionProjection A U) :=
          restrictionLift_comp A U m _ _
        _ = _ := by rw [h₁, h₂])

def toTopOpen (H : Sheaf (J (X := X)) (Type u)) : H ⟶ openSheaf ⊤ where
  hom := {
    app W := TypeCat.ofHom fun _ => ⟨homOfLE le_top⟩
    naturality W V f := by
      ext s
      change (_ : ULift (V.unop ⟶ (⊤ : Opens X))) = _
      exact Subsingleton.elim _ _ }

def topOpenIsTerminal : Limits.IsTerminal (openSheaf (⊤ : Opens X)) :=
  Limits.IsTerminal.ofUniqueHom toTopOpen (by
    intro H f
    ext W s
    change (_ : ULift (W.unop ⟶ (⊤ : Opens X))) = _
    exact Subsingleton.elim _ _)

/-- Native restriction corresponds to a genuine fixed-site display pullback
along the represented-open inclusion. This statement changes no scalars. -/
theorem restrictionIsPullback : IsPullback
    (restrictionDisplay A U).hom (restrictionProjection A U)
    (inclusion (show U ≤ ⊤ from le_top)) (toTopOpen A) := by
  have h := IsPullback.of_is_product' (restrictionIsProduct A U) (topOpenIsTerminal (X := X))
  convert h using 1 <;> apply (topOpenIsTerminal (X := X)).hom_ext

def nativeRestrictionFunctor : Sheaf (J (X := X)) (Type u) ⥤ TopCat.Sheaf (Type u) (TopCat.of U) where
  obj A := nativeRestriction A U
  map f := ⟨Functor.whiskerLeft (imageFunctor U).op f.hom⟩

def restrictionDisplayFunctor : Sheaf (J (X := X)) (Type u) ⥤ Over (openSheaf U) :=
  nativeRestrictionFunctor U ⋙ (nativeDisplayEquivalence U).functor

theorem restrictionProjection_naturality {A B : Sheaf (J (X := X)) (Type u)} (f : A ⟶ B) :
    ((restrictionDisplayFunctor U).map f).left ≫ restrictionProjection B U =
      restrictionProjection A U ≫ f := by
  ext W s
  exact (NatTrans.naturality_apply f.hom (restrictionBack U W.unop s.1).op s.2).symm

def globalDisplayFunctor : Sheaf (J (X := X)) (Type u) ⥤ Over (openSheaf (⊤ : Opens X)) where
  obj A := Over.mk (toTopOpen A)
  map f := Over.homMk f (by apply (topOpenIsTerminal (X := X)).hom_ext)

/-- The native-site display is isomorphic over the represented open to
Mathlib's chosen pullback of the original global display. -/
def restrictionPullbackIso : restrictionDisplay A U ≅
    (Over.pullback (inclusion (show U ≤ ⊤ from le_top))).obj ((globalDisplayFunctor (X := X)).obj A) :=
  Over.isoMk (restrictionIsPullback A U).flip.isoPullback
    ((restrictionIsPullback A U).flip.isoPullback_hom_snd)

/-- Restriction and fixed-site display pullback agree naturally for every
sheaf map, not only for isomorphisms or underlying objects. -/
def restrictionPullbackNatIso : restrictionDisplayFunctor U ≅
    globalDisplayFunctor ⋙ Over.pullback (inclusion (show U ≤ ⊤ from le_top)) :=
  NatIso.ofComponents (fun A => restrictionPullbackIso A U) (by
    intro A B f
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · change (((restrictionDisplayFunctor U).map f).left ≫
        (restrictionIsPullback B U).flip.isoPullback.hom) ≫ Limits.pullback.fst _ _ =
          ((restrictionIsPullback A U).flip.isoPullback.hom ≫
            Limits.pullback.lift (Limits.pullback.fst _ _ ≫ f) (Limits.pullback.snd _ _) _) ≫
              Limits.pullback.fst _ _
      simp only [Category.assoc, IsPullback.isoPullback_hom_fst,
        Limits.pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
      exact restrictionProjection_naturality U f
    · change (((restrictionDisplayFunctor U).map f).left ≫
        (restrictionIsPullback B U).flip.isoPullback.hom) ≫ Limits.pullback.snd _ _ =
          ((restrictionIsPullback A U).flip.isoPullback.hom ≫
            Limits.pullback.lift (Limits.pullback.fst _ _ ≫ f) (Limits.pullback.snd _ _) _) ≫
              Limits.pullback.snd _ _
      simp only [Category.assoc, IsPullback.isoPullback_hom_snd, Limits.pullback.lift_snd]
      exact Over.w ((restrictionDisplayFunctor U).map f))

end NativeRestriction
end SquareKit.SheafOpenCoverDescent

namespace SquareKit.SheafOpenCoverDescent
variable {X : Type u} [TopologicalSpace X] (U : Opens X)
def nativeDisplaySectionEquiv (L : TopCat.Sheaf (Type u) (TopCat.of U)) (W : Opens X) :
    ((nativeDisplayEquivalence U).functor.obj L).left.obj.obj (op W) ≃
      ((openSheaf U).obj.obj (op W) × L.obj.obj (op ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).obj W))) where
  toFun s := (s.1, s.2)
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end SquareKit.SheafOpenCoverDescent

namespace SquareKit.SheafOpenCoverDescent
variable {X : Type u} [TopologicalSpace X] (U : Opens X)
def displayNativeSectionEquiv (E : Over (openSheaf U)) (V : Opens U) :
    ((nativeDisplayEquivalence U).inverse.obj E).obj.obj (op V) ≃ E.left.obj.obj (op ((imageFunctor U).obj V)) where
  toFun s := s.1
  invFun s := ⟨s, by
    apply ULift.ext
    change (_ : (imageFunctor U).obj V ⟶ U) = _
    exact Subsingleton.elim _ _⟩
  left_inv s := by apply Subtype.ext; rfl
  right_inv _ := rfl
end SquareKit.SheafOpenCoverDescent

namespace SquareKit.SheafOpenCoverDescent
variable {X : Type u} [TopologicalSpace X] (U : Opens X)
def displayToNativeSection (E : Over (openSheaf U)) (W : Opens X)
    (s : E.left.obj.obj (op W)) :
    ((nativeDisplayEquivalence U).inverse.obj E).obj.obj (op ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).obj W)) :=
  ⟨E.left.obj.map ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app W).op s, by
    apply ULift.ext
    change (_ : (imageFunctor U).obj ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).obj W) ⟶ U) = _
    exact Subsingleton.elim _ _⟩
end SquareKit.SheafOpenCoverDescent

namespace SquareKit.SheafOpenCoverDescent
variable {X : Type u} [TopologicalSpace X] (U : Opens X)
theorem displayToNativeSection_restrict (E : Over (openSheaf U)) {V W : Opens X} (i : V ⟶ W)
    (s : E.left.obj.obj (op W)) :
    ((nativeDisplayEquivalence U).inverse.obj E).obj.map
      ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).map i).op (displayToNativeSection U E W s) =
      displayToNativeSection U E V (E.left.obj.map i.op s) := by
  apply Subtype.ext
  change (E.left.obj.map ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app W).op ≫
    E.left.obj.map ((imageFunctor U).map ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).map i)).op) s =
    (E.left.obj.map i.op ≫ E.left.obj.map
      ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app V).op) s
  have he : E.left.obj.map ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app W).op ≫
      E.left.obj.map ((imageFunctor U).map ((Opens.map (Opens.inclusion' (X := TopCat.of X) U)).map i)).op =
      E.left.obj.map i.op ≫ E.left.obj.map
        ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.adjunction.counit.app V).op := by
    rw [← E.left.obj.map_comp, ← E.left.obj.map_comp]
    rfl
  exact ConcreteCategory.congr_hom he s
end SquareKit.SheafOpenCoverDescent

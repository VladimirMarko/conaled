import SquareKit.SmoothNativeFunctor
import SquareKit.StackDescentTransformation

/-! Smooth arrow-valued natural transformations retain the complete native arrow data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid
open CategoryTheory ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B]
  [TopologicalSpace C] [ChartedSpace (Space m) C]
  [TopologicalSpace O] [ChartedSpace (Space n) O]
  [TopologicalSpace A] [ChartedSpace (Space n) A]
  {G : Operations B C} {H : Operations O A}
  (f g : Functor (m := m) (n := n) G H)

structure NaturalTransformation where
  app : B → A
  smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ app
  source : ∀ x, H.source (app x) = f.obj x
  target : ∀ x, H.target (app x) = g.obj x
  naturality : ∀ a, H.comp (f.map a) (app (G.target a)) ((f.target a).trans (source _).symm) =
    H.comp (app (G.source a)) (g.map a) ((target _).trans (g.source a).symm)

namespace NaturalTransformation
variable {f g}
@[ext] theorem ext {α β : NaturalTransformation f g} (h : α.app = β.app) : α = β := by
  cases α; cases β; cases h; rfl

variable [G.Laws] [H.Laws]
def toNatTrans (α : NaturalTransformation f g) : f.toFunctor ⟶ g.toFunctor where
  app x := ⟨α.app x,α.source x,α.target x⟩
  naturality {x y} a := by
    apply Subtype.ext
    change H.comp (f.map a.val) (α.app y) _ = H.comp (α.app x) (g.map a.val) _
    simpa only [a.property.1,a.property.2] using α.naturality a.val

def ofNatTrans (η : f.toFunctor ⟶ g.toFunctor)
    (hη : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (fun x : B => (η.app x).val)) :
    NaturalTransformation f g where
  app x := (η.app x).val
  smooth := hη
  source x := (η.app x).property.1
  target x := (η.app x).property.2
  naturality a := congrArg Subtype.val (η.naturality (show (show G.Object from G.source a) ⟶ (show G.Object from G.target a) from ⟨a,rfl,rfl⟩))

@[simp] theorem toNatTrans_ofNatTrans (η : f.toFunctor ⟶ g.toFunctor)
    (hη : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (fun x : B => (η.app x).val)) :
    (ofNatTrans η hη).toNatTrans = η := by
  apply CategoryTheory.NatTrans.ext
  funext x
  rfl

@[simp] theorem ofNatTrans_toNatTrans (α : NaturalTransformation f g) : ofNatTrans α.toNatTrans α.smooth = α := by
  apply ext
  rfl

theorem toNatTrans_injective : Function.Injective (toNatTrans (f := f) (g := g)) := by
  intro α β h
  apply ext
  funext x
  exact congrArg (fun η : f.toFunctor ⟶ g.toFunctor => (η.app x).val) h

variable [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A]
  (SH : H.Geometry (n := n))

def ident (f : Functor (m := m) (n := n) G H) : NaturalTransformation f f :=
  ofNatTrans (𝟙 f.toFunctor) (SH.unit_smooth.comp f.obj_smooth)

variable {h k : Functor (m := m) (n := n) G H}
def comp (α : NaturalTransformation f g) (β : NaturalTransformation g h) : NaturalTransformation f h :=
  ofNatTrans (α.toNatTrans ≫ β.toNatTrans)
    (SH.composition_smooth.comp
      (modelLift_smooth SH.target_etale.contMDiff SH.source_etale α.app β.app
        (fun x => (α.target x).trans (β.source x).symm) α.smooth β.smooth.continuous))

@[simp] theorem toNatTrans_ident (f : Functor (m := m) (n := n) G H) : (ident SH f).toNatTrans = 𝟙 f.toFunctor :=
  toNatTrans_ofNatTrans _ _
@[simp] theorem toNatTrans_comp (α : NaturalTransformation f g) (β : NaturalTransformation g h) :
    (comp SH α β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := toNatTrans_ofNatTrans _ _

@[simp] theorem ident_comp (α : NaturalTransformation f g) : comp SH (ident SH f) α = α := by
  apply toNatTrans_injective
  simp
@[simp] theorem comp_ident (α : NaturalTransformation f g) : comp SH α (ident SH g) = α := by
  apply toNatTrans_injective
  simp

theorem comp_assoc (α : NaturalTransformation f g) (β : NaturalTransformation g h)
    (γ : NaturalTransformation h k) : comp SH (comp SH α β) γ = comp SH α (comp SH β γ) := by
  apply toNatTrans_injective
  simp only [toNatTrans_comp,Category.assoc]

instance toNatTrans_isIso (α : NaturalTransformation f g) : IsIso α.toNatTrans :=
  NatIso.isIso_of_isIso_app _

def inverse (α : NaturalTransformation f g) : NaturalTransformation g f :=
  ofNatTrans (CategoryTheory.inv α.toNatTrans) (by
    have he : (fun x : B => ((CategoryTheory.inv α.toNatTrans).app x).val) = H.inverse ∘ α.app := by
      funext x
      rw [NatIso.isIso_inv_app]
      rw [← Groupoid.inv_eq_inv]
      rfl
    rw [he]
    exact SH.inverse_smooth.comp α.smooth)

@[simp] theorem toNatTrans_inverse (α : NaturalTransformation f g) :
    (inverse SH α).toNatTrans = CategoryTheory.inv α.toNatTrans := toNatTrans_ofNatTrans _ _

@[simp] theorem comp_inverse (α : NaturalTransformation f g) : comp SH α (inverse SH α) = ident SH f := by
  apply toNatTrans_injective
  simp
@[simp] theorem inverse_comp (α : NaturalTransformation f g) : comp SH (inverse SH α) α = ident SH g := by
  apply toNatTrans_injective
  simp

@[simp] theorem comp_app (α : NaturalTransformation f g) (β : NaturalTransformation g h) (x : B) :
    (comp SH α β).app x = H.comp (α.app x) (β.app x) ((α.target x).trans (β.source x).symm) := rfl

variable {d : ℕ} {V W : Type} [TopologicalSpace V] [ChartedSpace (Space d) V]
  [TopologicalSpace W] [ChartedSpace (Space d) W] {K : Operations V W} [K.Laws]

def whiskerLeft (e : Functor (m := d) (n := m) K G) (α : NaturalTransformation f g) :
    NaturalTransformation (e.comp f) (e.comp g) :=
  ofNatTrans (CategoryTheory.Functor.whiskerLeft e.toFunctor α.toNatTrans) (α.smooth.comp e.obj_smooth)

def whiskerRight (α : NaturalTransformation f g) (e : Functor (m := n) (n := d) H K) :
    NaturalTransformation (f.comp e) (g.comp e) :=
  ofNatTrans (CategoryTheory.Functor.whiskerRight α.toNatTrans e.toFunctor) (e.map_smooth.comp α.smooth)

/-- An actual arrow supplies a transformation between constant functors. -/
def constantArrow (x y : O) (a : A) (hs : H.source a = x) (ht : H.target a = y) :
    NaturalTransformation (Functor.constant (m := m) (n := n) G H x) (Functor.constant (m := m) (n := n) G H y) where
  app _ := a
  smooth := contMDiff_const
  source _ := hs
  target _ := ht
  naturality _ := by
    change H.comp (H.unit x) a _ = H.comp a (H.unit y) _
    have h₁ := Operations.Laws.id_comp (G := H) a
    have h₂ := Operations.Laws.comp_id (G := H) a
    simpa only [hs,ht] using h₁.trans h₂.symm

section Realization
open CategoryTheory.Limits
variable [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C]
  (SG : G.Geometry (n := m)) (α : NaturalTransformation f g)

theorem realization_source : ManifoldRealization.map α.app α.smooth ≫ Realization.source H SH =
    ManifoldRealization.map f.obj f.obj_smooth := by
  rw [Realization.source, ← ManifoldRealization.map_comp]
  congr 1
  exact funext α.source

theorem realization_target : ManifoldRealization.map α.app α.smooth ≫ Realization.target H SH =
    ManifoldRealization.map g.obj g.obj_smooth := by
  rw [Realization.target, ← ManifoldRealization.map_comp]
  congr 1
  exact funext α.target

def naturalityLeft (a : C) : SH.Composable :=
  ⟨(f.map a,α.app (G.target a)),(f.target a).trans (α.source _).symm⟩
def naturalityRight (a : C) : SH.Composable :=
  ⟨(α.app (G.source a),g.map a),(α.target _).trans (g.source a).symm⟩

include SG in
theorem naturalityLeft_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (naturalityLeft SH α) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale f.map (α.app ∘ G.target) _
    f.map_smooth (α.smooth.comp SG.target_etale.contMDiff).continuous

include SG in
theorem naturalityRight_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (naturalityRight SH α) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale (α.app ∘ G.source) g.map _
    (α.smooth.comp SG.source_etale.contMDiff) g.map_smooth.continuous

theorem naturalityLeft_first : ManifoldRealization.map (naturalityLeft SH α) (naturalityLeft_smooth SH SG α) ≫
    Realization.first H SH = ManifoldRealization.map f.map f.map_smooth := by
  rw [Realization.first, ← ManifoldRealization.map_comp]
  rfl

theorem naturalityLeft_second : ManifoldRealization.map (naturalityLeft SH α) (naturalityLeft_smooth SH SG α) ≫
    Realization.second H SH = Realization.target G SG ≫ ManifoldRealization.map α.app α.smooth := by
  rw [Realization.second, Realization.target, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  rfl

theorem naturalityRight_first : ManifoldRealization.map (naturalityRight SH α) (naturalityRight_smooth SH SG α) ≫
    Realization.first H SH = Realization.source G SG ≫ ManifoldRealization.map α.app α.smooth := by
  rw [Realization.first, Realization.source, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  rfl

theorem naturalityRight_second : ManifoldRealization.map (naturalityRight SH α) (naturalityRight_smooth SH SG α) ≫
    Realization.second H SH = ManifoldRealization.map g.map g.map_smooth := by
  rw [Realization.second, ← ManifoldRealization.map_comp]
  rfl

/-- Native naturality becomes an equality of actual represented arrow morphisms. -/
theorem realization_naturality :
    ManifoldRealization.map (naturalityLeft SH α) (naturalityLeft_smooth SH SG α) ≫
      ManifoldRealization.map H.composition SH.composition_smooth =
    ManifoldRealization.map (naturalityRight SH α) (naturalityRight_smooth SH SG α) ≫
      ManifoldRealization.map H.composition SH.composition_smooth := by
  rw [← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  congr 1
  exact funext α.naturality

/-- A smooth native transformation acts on all generalized objects and arrows. -/
def realizedNatTrans (Y : Sheaf SmoothOpenSite.topology Type) :
    Functor.realizedFunctor SG SH f Y ⟶ Functor.realizedFunctor SG SH g Y where
  app x := ⟨x.map ≫ ManifoldRealization.map α.app α.smooth,by
    change (x.map ≫ ManifoldRealization.map α.app α.smooth) ≫ Realization.source H SH = _
    rw [Category.assoc,realization_source SH α]
    rfl,by
    change (x.map ≫ ManifoldRealization.map α.app α.smooth) ≫ Realization.target H SH = _
    rw [Category.assoc,realization_target SH α]
    rfl⟩
  naturality {x y} a := by
    apply SheafGroupoid.Operations.Arrow.ext
    have hl : ∀ hh, Realization.pairMap H SH (a.map ≫ ManifoldRealization.map f.map f.map_smooth)
        (y.map ≫ ManifoldRealization.map α.app α.smooth) hh =
        a.map ≫ ManifoldRealization.map (naturalityLeft SH α) (naturalityLeft_smooth SH SG α) := by
      intro hh
      apply (Realization.square H SH).hom_ext
      · rw [Realization.pairMap_first,Category.assoc,naturalityLeft_first SH SG α]
      · rw [Realization.pairMap_second,Category.assoc,naturalityLeft_second SH SG α,← Category.assoc]
        exact (congrArg (fun z : Y ⟶ object m B => z ≫ ManifoldRealization.map α.app α.smooth) a.target).symm
    have hr : ∀ hh, Realization.pairMap H SH (x.map ≫ ManifoldRealization.map α.app α.smooth)
        (a.map ≫ ManifoldRealization.map g.map g.map_smooth) hh =
        a.map ≫ ManifoldRealization.map (naturalityRight SH α) (naturalityRight_smooth SH SG α) := by
      intro hh
      apply (Realization.square H SH).hom_ext
      · rw [Realization.pairMap_first,Category.assoc,naturalityRight_first SH SG α,← Category.assoc]
        exact (congrArg (fun z : Y ⟶ object m B => z ≫ ManifoldRealization.map α.app α.smooth) a.source).symm
      · rw [Realization.pairMap_second,Category.assoc,naturalityRight_second SH SG α]
    change pullback.lift (a.map ≫ ManifoldRealization.map f.map f.map_smooth)
      (y.map ≫ ManifoldRealization.map α.app α.smooth) _ ≫ Realization.composition H SH =
      pullback.lift (x.map ≫ ManifoldRealization.map α.app α.smooth)
        (a.map ≫ ManifoldRealization.map g.map g.map_smooth) _ ≫ Realization.composition H SH
    rw [Realization.pairMap_composition,Realization.pairMap_composition,hl,hr,
      Category.assoc,Category.assoc,realization_naturality SH SG α]

open scoped CategoryTheory.Pseudofunctor.StrongTrans
/-- The all-stage components form an actual modification, including restriction coherence. -/
def realizedModification : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g where
  as.app Y := Cat.Hom₂.ofNatTrans (realizedNatTrans SH SG α Y.as.unop)
  as.naturality r := by
    rcases r with ⟨r⟩
    apply Cat.Hom₂.ext
    apply CategoryTheory.NatTrans.ext
    funext x
    dsimp [Functor.realizedTransformation, SheafGroupoid.Operations.pseudofunctor,
      SheafGroupoid.Operations.functor, CategoryTheory.Functor.toPseudofunctor',
      pseudofunctorOfIsLocallyDiscrete]
    simp only [Category.comp_id,Category.id_comp]
    apply SheafGroupoid.Operations.Arrow.ext
    rfl

theorem realizedModification_injective : Function.Injective (realizedModification SH SG (f := f) (g := g)) := by
  intro α β hαβ
  apply ext
  have h := congrArg (fun Γ : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g =>
    ((Γ.as.app (.mk (Opposite.op (object m B)))).toNatTrans.app
      (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))).map) hαβ
  change (𝟙 (object m B)) ≫ ManifoldRealization.map α.app α.smooth =
    (𝟙 (object m B)) ≫ ManifoldRealization.map β.app β.smooth at h
  simp only [Category.id_comp] at h
  exact ManifoldRealization.map_injective α.smooth β.smooth h

variable (Γ : Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g)

def modificationComponent {Y : Sheaf SmoothOpenSite.topology Type}
    (x : (Realization.operations G SG).Object Y) :=
  (Γ.as.app (.mk (Opposite.op Y))).toNatTrans.app x

def universalComponent : object m B ⟶ object n A :=
  (modificationComponent SH SG Γ (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))).map

/-- Modification naturality recovers every component from its universal represented component. -/
theorem modificationComponent_map {Y : Sheaf SmoothOpenSite.topology Type}
    (x : (Realization.operations G SG).Object Y) :
    (modificationComponent SH SG Γ x).map = x.map ≫ universalComponent SH SG Γ := by
  have h := StackDescentTransformation.modification_naturality Γ.as x.map
    (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))
  dsimp [StackDescentTransformation.comparison,Functor.realizedTransformation,
    SheafGroupoid.Operations.pseudofunctor,SheafGroupoid.Operations.functor,
    CategoryTheory.Functor.toPseudofunctor',pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc] at h
  simp only [Cat.Hom.toNatIso_hom, Iso.refl_hom, Cat.Hom.toNatTrans_id,
    CategoryTheory.NatTrans.id_app] at h
  change modificationComponent SH SG Γ x ≫ 𝟙 _ = 𝟙 _ ≫
    ((Realization.operations H SH).restriction x.map).map
      (modificationComponent SH SG Γ (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))) at h
  simp only [Category.comp_id,Category.id_comp] at h
  exact congrArg SheafGroupoid.Operations.Arrow.map h

def recoveredApp : B → A := ManifoldRealization.reconstruct (universalComponent SH SG Γ)
theorem recoveredApp_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (recoveredApp SH SG Γ) :=
  ManifoldRealization.reconstruct_smooth _
@[simp] theorem recoveredApp_realization :
    ManifoldRealization.map (recoveredApp SH SG Γ) (recoveredApp_smooth SH SG Γ) = universalComponent SH SG Γ :=
  ManifoldRealization.map_reconstruct _

theorem universalComponent_source : universalComponent SH SG Γ ≫ Realization.source H SH =
    ManifoldRealization.map f.obj f.obj_smooth :=
  (modificationComponent SH SG Γ (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))).source.trans
    (Category.id_comp _)

theorem universalComponent_target : universalComponent SH SG Γ ≫ Realization.target H SH =
    ManifoldRealization.map g.obj g.obj_smooth :=
  (modificationComponent SH SG Γ (⟨𝟙 (object m B)⟩ : (Realization.operations G SG).Object (object m B))).target.trans
    (Category.id_comp _)

theorem recoveredApp_source (x : B) : H.source (recoveredApp SH SG Γ x) = f.obj x := by
  apply congrFun (ManifoldRealization.map_injective (n := m) (m := n)
    (f := H.source ∘ recoveredApp SH SG Γ) (g := f.obj)
    (SH.source_etale.contMDiff.comp (recoveredApp_smooth SH SG Γ)) f.obj_smooth _) x
  rw [ManifoldRealization.map_comp (recoveredApp SH SG Γ) H.source
    (recoveredApp_smooth SH SG Γ) SH.source_etale.contMDiff,recoveredApp_realization]
  exact universalComponent_source SH SG Γ

theorem recoveredApp_target (x : B) : H.target (recoveredApp SH SG Γ x) = g.obj x := by
  apply congrFun (ManifoldRealization.map_injective (n := m) (m := n)
    (f := H.target ∘ recoveredApp SH SG Γ) (g := g.obj)
    (SH.target_etale.contMDiff.comp (recoveredApp_smooth SH SG Γ)) g.obj_smooth _) x
  rw [ManifoldRealization.map_comp (recoveredApp SH SG Γ) H.target
    (recoveredApp_smooth SH SG Γ) SH.target_etale.contMDiff,recoveredApp_realization]
  exact universalComponent_target SH SG Γ

def recoveredLeft (a : C) : SH.Composable :=
  ⟨(f.map a,recoveredApp SH SG Γ (G.target a)),(f.target a).trans (recoveredApp_source SH SG Γ _).symm⟩
def recoveredRight (a : C) : SH.Composable :=
  ⟨(recoveredApp SH SG Γ (G.source a),g.map a),(recoveredApp_target SH SG Γ _).trans (g.source a).symm⟩

theorem recoveredLeft_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (recoveredLeft SH SG Γ) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale f.map (recoveredApp SH SG Γ ∘ G.target) _
    f.map_smooth ((recoveredApp_smooth SH SG Γ).comp SG.target_etale.contMDiff).continuous

theorem recoveredRight_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (recoveredRight SH SG Γ) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale (recoveredApp SH SG Γ ∘ G.source) g.map _
    ((recoveredApp_smooth SH SG Γ).comp SG.source_etale.contMDiff) g.map_smooth.continuous

theorem recoveredLeft_first : ManifoldRealization.map (recoveredLeft SH SG Γ) (recoveredLeft_smooth SH SG Γ) ≫
    Realization.first H SH = ManifoldRealization.map f.map f.map_smooth := by
  rw [Realization.first,← ManifoldRealization.map_comp]
  rfl

theorem recoveredLeft_second : ManifoldRealization.map (recoveredLeft SH SG Γ) (recoveredLeft_smooth SH SG Γ) ≫
    Realization.second H SH = Realization.target G SG ≫ universalComponent SH SG Γ := by
  rw [← recoveredApp_realization SH SG Γ, Realization.second, Realization.target,
    ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  rfl

theorem recoveredRight_first : ManifoldRealization.map (recoveredRight SH SG Γ) (recoveredRight_smooth SH SG Γ) ≫
    Realization.first H SH = Realization.source G SG ≫ universalComponent SH SG Γ := by
  rw [← recoveredApp_realization SH SG Γ, Realization.first, Realization.source,
    ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  rfl

theorem recoveredRight_second : ManifoldRealization.map (recoveredRight SH SG Γ) (recoveredRight_smooth SH SG Γ) ≫
    Realization.second H SH = ManifoldRealization.map g.map g.map_smooth := by
  rw [Realization.second,← ManifoldRealization.map_comp]
  rfl

theorem recoveredApp_realization_naturality :
    ManifoldRealization.map (recoveredLeft SH SG Γ) (recoveredLeft_smooth SH SG Γ) ≫
      ManifoldRealization.map H.composition SH.composition_smooth =
    ManifoldRealization.map (recoveredRight SH SG Γ) (recoveredRight_smooth SH SG Γ) ≫
      ManifoldRealization.map H.composition SH.composition_smooth := by
  let x : (Realization.operations G SG).Object (object m C) := ⟨Realization.source G SG⟩
  let y : (Realization.operations G SG).Object (object m C) := ⟨Realization.target G SG⟩
  let u : x ⟶ y := ⟨𝟙 (object m C),Category.id_comp _,Category.id_comp _⟩
  have h := congrArg SheafGroupoid.Operations.Arrow.map
    ((Γ.as.app (.mk (Opposite.op (object m C)))).toNatTrans.naturality u)
  change pullback.lift (ManifoldRealization.map f.map f.map_smooth) (modificationComponent SH SG Γ y).map _ ≫
      Realization.composition H SH =
    pullback.lift (modificationComponent SH SG Γ x).map (ManifoldRealization.map g.map g.map_smooth) _ ≫
      Realization.composition H SH at h
  have hl : ∀ hh, Realization.pairMap H SH (ManifoldRealization.map f.map f.map_smooth)
      (modificationComponent SH SG Γ y).map hh =
      ManifoldRealization.map (recoveredLeft SH SG Γ) (recoveredLeft_smooth SH SG Γ) := by
    intro hh
    apply (Realization.square H SH).hom_ext
    · rw [Realization.pairMap_first,recoveredLeft_first]
    · rw [Realization.pairMap_second,recoveredLeft_second,modificationComponent_map]
  have hr : ∀ hh, Realization.pairMap H SH (modificationComponent SH SG Γ x).map
      (ManifoldRealization.map g.map g.map_smooth) hh =
      ManifoldRealization.map (recoveredRight SH SG Γ) (recoveredRight_smooth SH SG Γ) := by
    intro hh
    apply (Realization.square H SH).hom_ext
    · rw [Realization.pairMap_first,recoveredRight_first,modificationComponent_map]
    · rw [Realization.pairMap_second,recoveredRight_second]
  rw [Realization.pairMap_composition,Realization.pairMap_composition,hl,hr] at h
  exact h

theorem recoveredApp_naturality (a : C) :
    H.comp (f.map a) (recoveredApp SH SG Γ (G.target a)) ((f.target a).trans (recoveredApp_source SH SG Γ _).symm) =
    H.comp (recoveredApp SH SG Γ (G.source a)) (g.map a) ((recoveredApp_target SH SG Γ _).trans (g.source a).symm) := by
  have he : H.composition ∘ recoveredLeft SH SG Γ = H.composition ∘ recoveredRight SH SG Γ := by
    apply ManifoldRealization.map_injective
      (SH.composition_smooth.comp (recoveredLeft_smooth SH SG Γ))
      (SH.composition_smooth.comp (recoveredRight_smooth SH SG Γ))
    rw [ManifoldRealization.map_comp (recoveredLeft SH SG Γ) H.composition
      (recoveredLeft_smooth SH SG Γ) SH.composition_smooth,
      ManifoldRealization.map_comp (recoveredRight SH SG Γ) H.composition
      (recoveredRight_smooth SH SG Γ) SH.composition_smooth]
    exact recoveredApp_realization_naturality SH SG Γ
  exact congrFun he a

def fromModification : NaturalTransformation f g where
  app := recoveredApp SH SG Γ
  smooth := recoveredApp_smooth SH SG Γ
  source := recoveredApp_source SH SG Γ
  target := recoveredApp_target SH SG Γ
  naturality := recoveredApp_naturality SH SG Γ

@[simp] theorem fromModification_realizedModification :
    fromModification SH SG (realizedModification SH SG α) = α := by
  apply ext
  change ManifoldRealization.reconstruct ((𝟙 (object m B)) ≫
    ManifoldRealization.map α.app α.smooth) = α.app
  rw [Category.id_comp,ManifoldRealization.reconstruct_map]

@[simp] theorem realizedModification_fromModification :
    realizedModification SH SG (fromModification SH SG Γ) = Γ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  apply SheafGroupoid.Operations.Arrow.ext
  change x.map ≫ ManifoldRealization.map (recoveredApp SH SG Γ) (recoveredApp_smooth SH SG Γ) =
    (modificationComponent SH SG Γ x).map
  rw [recoveredApp_realization,modificationComponent_map]

/-- Smooth arrow-valued transformations recover all modifications, at arbitrary sheaf stages. -/
def modificationEquiv : NaturalTransformation f g ≃
    (Functor.realizedTransformation SG SH f ⟶ Functor.realizedTransformation SG SH g) where
  toFun := realizedModification SH SG
  invFun := fromModification SH SG
  left_inv := fromModification_realizedModification SH SG
  right_inv := realizedModification_fromModification SH SG

@[simp] theorem realizedModification_ident :
    realizedModification SH SG (ident SH f) = 𝟙 (Functor.realizedTransformation SG SH f) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  apply SheafGroupoid.Operations.Arrow.ext
  change x.map ≫ ManifoldRealization.map (H.unit ∘ f.obj) _ =
    (x.map ≫ ManifoldRealization.map f.obj f.obj_smooth) ≫ (Realization.operations H SH).unit
  rw [ManifoldRealization.map_comp f.obj H.unit f.obj_smooth SH.unit_smooth,Category.assoc]
  rfl

def compositionPair (β : NaturalTransformation g h) (x : B) : SH.Composable :=
  ⟨(α.app x,β.app x),(α.target x).trans (β.source x).symm⟩

theorem compositionPair_smooth (β : NaturalTransformation g h) :
    ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (compositionPair SH α β) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale α.app β.app _ α.smooth β.smooth.continuous

theorem compositionPair_first (β : NaturalTransformation g h) :
    ManifoldRealization.map (compositionPair SH α β) (compositionPair_smooth SH α β) ≫
      Realization.first H SH = ManifoldRealization.map α.app α.smooth := by
  rw [Realization.first,← ManifoldRealization.map_comp]
  rfl

theorem compositionPair_second (β : NaturalTransformation g h) :
    ManifoldRealization.map (compositionPair SH α β) (compositionPair_smooth SH α β) ≫
      Realization.second H SH = ManifoldRealization.map β.app β.smooth := by
  rw [Realization.second,← ManifoldRealization.map_comp]
  rfl

@[simp] theorem realizedModification_comp (β : NaturalTransformation g h) :
    realizedModification SH SG (comp SH α β) = realizedModification SH SG α ≫ realizedModification SH SG β := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro Y
  apply Cat.Hom₂.ext
  apply CategoryTheory.NatTrans.ext
  funext x
  apply SheafGroupoid.Operations.Arrow.ext
  have hp : ∀ hh, Realization.pairMap H SH
      (x.map ≫ ManifoldRealization.map α.app α.smooth)
      (x.map ≫ ManifoldRealization.map β.app β.smooth) hh =
      x.map ≫ ManifoldRealization.map (compositionPair SH α β) (compositionPair_smooth SH α β) := by
    intro hh
    apply (Realization.square H SH).hom_ext
    · rw [Realization.pairMap_first,Category.assoc,compositionPair_first]
    · rw [Realization.pairMap_second,Category.assoc,compositionPair_second]
  change x.map ≫ ManifoldRealization.map (H.composition ∘ compositionPair SH α β) _ =
    pullback.lift (x.map ≫ ManifoldRealization.map α.app α.smooth)
      (x.map ≫ ManifoldRealization.map β.app β.smooth) _ ≫ Realization.composition H SH
  rw [Realization.pairMap_composition,hp,Category.assoc,
    ManifoldRealization.map_comp (compositionPair SH α β) H.composition
      (compositionPair_smooth SH α β) SH.composition_smooth]

@[simp] theorem realizedModification_comp_inverse :
    realizedModification SH SG α ≫ realizedModification SH SG (inverse SH α) =
      𝟙 (Functor.realizedTransformation SG SH f) := by
  rw [← realizedModification_comp,comp_inverse,realizedModification_ident]

@[simp] theorem realizedModification_inverse_comp :
    realizedModification SH SG (inverse SH α) ≫ realizedModification SH SG α =
      𝟙 (Functor.realizedTransformation SG SH g) := by
  rw [← realizedModification_comp,inverse_comp,realizedModification_ident]

/-- Every smooth groupoid transformation realizes as an isomorphism of all-stage functors. -/
def realizedModificationIso : Functor.realizedTransformation SG SH f ≅ Functor.realizedTransformation SG SH g where
  hom := realizedModification SH SG α
  inv := realizedModification SH SG (inverse SH α)
  hom_inv_id := realizedModification_comp_inverse SH SG α
  inv_hom_id := realizedModification_inverse_comp SH SG α

end Realization
end NaturalTransformation
end SquareKit.SmoothNativeGroupoid

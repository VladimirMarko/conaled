import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import SquareKit.SmoothNativeGroupoidRealization

/-! Smooth functors preserve the native object and arrow operations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid
open CategoryTheory ManifoldRealization
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B]
  [TopologicalSpace C] [ChartedSpace (Space m) C]
  [TopologicalSpace O] [ChartedSpace (Space n) O]
  [TopologicalSpace A] [ChartedSpace (Space n) A]
  (G : Operations B C) (H : Operations O A)

structure Functor where
  obj : B → O
  map : C → A
  obj_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ obj
  map_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ map
  source : ∀ a, H.source (map a) = obj (G.source a)
  target : ∀ a, H.target (map a) = obj (G.target a)
  unit : ∀ x, map (G.unit x) = H.unit (obj x)
  composition : ∀ a b (h : G.target a = G.source b),
    map (G.comp a b h) = H.comp (map a) (map b) ((target a).trans ((congrArg obj h).trans (source b).symm))

namespace Functor
variable {G H}

def ident (G : Operations B C) : Functor (m := m) (n := m) G G where
  obj := id
  map := id
  obj_smooth := contMDiff_id
  map_smooth := contMDiff_id
  source _ := rfl
  target _ := rfl
  unit _ := rfl
  composition _ _ _ := rfl

variable {k : ℕ} {V W : Type} [TopologicalSpace V] [ChartedSpace (Space k) V]
  [TopologicalSpace W] [ChartedSpace (Space k) W] {K : Operations V W}
def comp (f : Functor (m := m) (n := n) G H) (g : Functor (m := n) (n := k) H K) : Functor (m := m) (n := k) G K where
  obj := g.obj ∘ f.obj
  map := g.map ∘ f.map
  obj_smooth := g.obj_smooth.comp f.obj_smooth
  map_smooth := g.map_smooth.comp f.map_smooth
  source a := (g.source (f.map a)).trans (congrArg g.obj (f.source a))
  target a := (g.target (f.map a)).trans (congrArg g.obj (f.target a))
  unit x := (congrArg g.map (f.unit x)).trans (g.unit (f.obj x))
  composition a b h := (congrArg g.map (f.composition a b h)).trans (g.composition _ _ _)

@[ext] theorem ext {f g : Functor (m := m) (n := n) G H} (ho : f.obj = g.obj) (ha : f.map = g.map) : f = g := by
  cases f; cases g; cases ho; cases ha; rfl

@[simp] theorem ident_comp (f : Functor (m := m) (n := n) G H) : (ident G).comp f = f := by ext <;> rfl
@[simp] theorem comp_ident (f : Functor (m := m) (n := n) G H) : f.comp (ident H) = f := by ext <;> rfl

variable [G.Laws] [H.Laws]
def toFunctor (f : Functor (m := m) (n := n) G H) : G.Object ⥤ H.Object where
  obj := f.obj
  map a := ⟨f.map a.val,(f.source a.val).trans (congrArg f.obj a.property.1),
    (f.target a.val).trans (congrArg f.obj a.property.2)⟩
  map_id x := Subtype.ext (f.unit x)
  map_comp a b := Subtype.ext (f.composition a.val b.val _)

theorem inverse (f : Functor (m := m) (n := n) G H) (a : C) : f.map (G.inverse a) = H.inverse (f.map a) := by
  let q : (show G.Object from G.source a) ⟶ (show G.Object from G.target a) := ⟨a,rfl,rfl⟩
  have hi := (f.toFunctor).map_inv q
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv] at hi
  exact congrArg Subtype.val hi

def betweenUnits (f : B → O) (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f) :
    Functor (m := m) (n := n) (Unit.operations B) (Unit.operations O) where
  obj := f
  map := f
  obj_smooth := hf
  map_smooth := hf
  source _ := rfl
  target _ := rfl
  unit _ := rfl
  composition _ _ _ := rfl

/-- A constant functor retains the target object's full isotropy as possible transformations. -/
def constant (G : Operations B C) (H : Operations O A) [H.Laws] (x : O) :
    Functor (m := m) (n := n) G H where
  obj _ := x
  map _ := H.unit x
  obj_smooth := contMDiff_const
  map_smooth := contMDiff_const
  source _ := Operations.Laws.unit_source (G := H) x
  target _ := Operations.Laws.unit_target (G := H) x
  unit _ := rfl
  composition _ _ _ := by
    symm
    simpa only [Operations.Laws.unit_source] using Operations.Laws.id_comp (G := H) (H.unit x)

section Realization
open CategoryTheory.Limits SmoothEtalePullback
variable [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C]
  [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A]
  (SG : G.Geometry (n := m)) (SH : H.Geometry (n := n)) (f : Functor (m := m) (n := n) G H)

def composableMap (z : SG.Composable) : SH.Composable :=
  ⟨(f.map z.val.1,f.map z.val.2),(f.target z.val.1).trans
    ((congrArg f.obj z.property).trans (f.source z.val.2).symm)⟩

omit [IsManifold (modelWithCorners n) ∞ O] in
theorem composableMap_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
    (composableMap SG SH f) :=
  modelLift_smooth SH.target_etale.contMDiff SH.source_etale
    (fun z : SG.Composable => f.map z.val.1) (fun z => f.map z.val.2) _
    (f.map_smooth.comp (sheets SG.target_etale.contMDiff SG.source_etale).smooth_proj)
    (f.map_smooth.continuous.comp (model_second_smooth SG.target_etale.contMDiff SG.source_etale).continuous)

theorem realization_source : ManifoldRealization.map f.map f.map_smooth ≫ Realization.source H SH =
    Realization.source G SG ≫ ManifoldRealization.map f.obj f.obj_smooth := by
  rw [Realization.source, Realization.source, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  congr 1
  exact funext f.source

theorem realization_target : ManifoldRealization.map f.map f.map_smooth ≫ Realization.target H SH =
    Realization.target G SG ≫ ManifoldRealization.map f.obj f.obj_smooth := by
  rw [Realization.target, Realization.target, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  congr 1
  exact funext f.target

theorem realization_unit : ManifoldRealization.map G.unit SG.unit_smooth ≫ ManifoldRealization.map f.map f.map_smooth =
    ManifoldRealization.map f.obj f.obj_smooth ≫ ManifoldRealization.map H.unit SH.unit_smooth := by
  rw [← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  congr 1
  exact funext f.unit

def composableHom : pullback (Realization.target G SG) (Realization.source G SG) ⟶
    pullback (Realization.target H SH) (Realization.source H SH) :=
  (Realization.comparison G SG).inv ≫ ManifoldRealization.map (composableMap SG SH f)
    (composableMap_smooth SG SH f) ≫ (Realization.comparison H SH).hom

/-- The full composition equation is transported through the actual pair manifolds. -/
theorem realization_composition : Realization.composition G SG ≫ ManifoldRealization.map f.map f.map_smooth =
    composableHom SG SH f ≫ Realization.composition H SH := by
  unfold composableHom Realization.composition
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
  congr 2
  funext z
  exact f.composition z.val.1 z.val.2 z.property

theorem composableHom_fst : composableHom SG SH f ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ ManifoldRealization.map f.map f.map_smooth := by
  have hm : ManifoldRealization.map (composableMap SG SH f) (composableMap_smooth SG SH f) ≫
      Realization.first H SH = Realization.first G SG ≫ ManifoldRealization.map f.map f.map_smooth := by
    rw [Realization.first, Realization.first, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
    rfl
  unfold composableHom
  simp only [Category.assoc, (Realization.square H SH).isoPullback_hom_fst]
  have hG := (Realization.square G SG).isoPullback_hom_fst
  change (Realization.comparison G SG).hom ≫ pullback.fst _ _ = Realization.first G SG at hG
  rw [hm, ← Category.assoc, ← hG]
  simp

theorem composableHom_snd : composableHom SG SH f ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ ManifoldRealization.map f.map f.map_smooth := by
  have hm : ManifoldRealization.map (composableMap SG SH f) (composableMap_smooth SG SH f) ≫
      Realization.second H SH = Realization.second G SG ≫ ManifoldRealization.map f.map f.map_smooth := by
    rw [Realization.second, Realization.second, ← ManifoldRealization.map_comp, ← ManifoldRealization.map_comp]
    rfl
  unfold composableHom
  simp only [Category.assoc, (Realization.square H SH).isoPullback_hom_snd]
  have hG := (Realization.square G SG).isoPullback_hom_snd
  change (Realization.comparison G SG).hom ≫ pullback.snd _ _ = Realization.second G SG at hG
  rw [hm, ← Category.assoc, ← hG]
  simp

def realizedFunctor (X : Sheaf SmoothOpenSite.topology Type) :
    (Realization.operations G SG).Object X ⥤ (Realization.operations H SH).Object X where
  obj x := ⟨x.map ≫ ManifoldRealization.map f.obj f.obj_smooth⟩
  map a := ⟨a.map ≫ ManifoldRealization.map f.map f.map_smooth,
    by
      change (a.map ≫ ManifoldRealization.map f.map f.map_smooth) ≫ Realization.source H SH = _
      rw [Category.assoc, realization_source SG SH f, ← Category.assoc]
      exact congrArg (fun z : X ⟶ object m B => z ≫ ManifoldRealization.map f.obj f.obj_smooth) a.source,
    by
      change (a.map ≫ ManifoldRealization.map f.map f.map_smooth) ≫ Realization.target H SH = _
      rw [Category.assoc, realization_target SG SH f, ← Category.assoc]
      exact congrArg (fun z : X ⟶ object m B => z ≫ ManifoldRealization.map f.obj f.obj_smooth) a.target⟩
  map_id x := by
    apply SheafGroupoid.Operations.Arrow.ext
    change (x.map ≫ ManifoldRealization.map G.unit SG.unit_smooth) ≫ _ = (x.map ≫ _) ≫ _
    rw [Category.assoc, realization_unit SG SH f, Category.assoc]
    rfl
  map_comp a b := by
    apply SheafGroupoid.Operations.Arrow.ext
    change (pullback.lift a.map b.map _ ≫ Realization.composition G SG) ≫ _ =
      pullback.lift (a.map ≫ ManifoldRealization.map f.map f.map_smooth)
        (b.map ≫ ManifoldRealization.map f.map f.map_smooth) _ ≫ Realization.composition H SH
    rw [Category.assoc, realization_composition SG SH f, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, composableHom_fst SG SH f, pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, composableHom_snd SG SH f, pullback.lift_snd_assoc, pullback.lift_snd]

@[simp] theorem realizedFunctor_restriction {X Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    (Realization.operations G SG).restriction r ⋙ realizedFunctor SG SH f Y =
      realizedFunctor SG SH f X ⋙ (Realization.operations H SH).restriction r := rfl

open scoped CategoryTheory.Pseudofunctor.StrongTrans
def realizedTransformation :
    (Realization.operations G SG).pseudofunctor ⟶ (Realization.operations H SH).pseudofunctor where
  app X := (realizedFunctor SG SH f X.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro X Y a b h
    obtain rfl := LocallyDiscrete.eq_of_hom h
    have hh : h = 𝟙 a := Subsingleton.elim _ _
    subst h
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    simp
  naturality_id X := by
    cases X
    apply Cat.Hom₂.ext
    ext x
    dsimp [SheafGroupoid.Operations.pseudofunctor, SheafGroupoid.Operations.functor,
      CategoryTheory.Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete]
    simp
  naturality_comp a b := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    apply Cat.Hom₂.ext
    ext x
    dsimp [SheafGroupoid.Operations.pseudofunctor, SheafGroupoid.Operations.functor,
      CategoryTheory.Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete]
    simp

private theorem generalizedArrow_hext {L : SheafGroupoid.Operations SmoothOpenSite.topology}
    {Y : Sheaf SmoothOpenSite.topology Type} {x x' y y' : L.Object Y}
    (hx : x = x') (hy : y = y') (a : L.Arrow x y) (b : L.Arrow x' y') (hab : a.map = b.map) : HEq a b := by
  cases hx
  cases hy
  apply heq_of_eq
  apply SheafGroupoid.Operations.Arrow.ext
  exact hab

variable {k : ℕ} {V W : Type}
  [TopologicalSpace V] [ChartedSpace (Space k) V] [IsManifold (modelWithCorners k) ∞ V]
  [TopologicalSpace W] [ChartedSpace (Space k) W] [IsManifold (modelWithCorners k) ∞ W]
  {K : Operations V W} [K.Laws] (SK : K.Geometry (n := k))
  (g : Functor (m := n) (n := k) H K)

theorem realizedFunctor_comp (Y : Sheaf SmoothOpenSite.topology Type) :
    realizedFunctor SG SH f Y ⋙ realizedFunctor SH SK g Y = realizedFunctor SG SK (f.comp g) Y := by
  have ho : ∀ x, (realizedFunctor SG SH f Y ⋙ realizedFunctor SH SK g Y).obj x =
      (realizedFunctor SG SK (f.comp g) Y).obj x := by
    intro x
    apply congrArg SheafGroupoid.Operations.Object.mk
    change (x.map ≫ ManifoldRealization.map f.obj f.obj_smooth) ≫ ManifoldRealization.map g.obj g.obj_smooth =
      x.map ≫ ManifoldRealization.map (g.obj ∘ f.obj) _
    rw [ManifoldRealization.map_comp f.obj g.obj f.obj_smooth g.obj_smooth,Category.assoc]
  apply CategoryTheory.Functor.hext ho
  intro x y a
  apply generalizedArrow_hext (ho x) (ho y)
  change (a.map ≫ ManifoldRealization.map f.map f.map_smooth) ≫ ManifoldRealization.map g.map g.map_smooth =
    a.map ≫ ManifoldRealization.map (g.map ∘ f.map) _
  rw [ManifoldRealization.map_comp f.map g.map f.map_smooth g.map_smooth,Category.assoc]

/-- All-stage realization respects native functor composition, including restriction coherence. -/
def realizedTransformationComp : realizedTransformation SG SH f ≫ realizedTransformation SH SK g ≅
    realizedTransformation SG SK (f.comp g) :=
  Pseudofunctor.StrongTrans.isoMk (fun Y =>
    eqToIso (congrArg CategoryTheory.Functor.toCatHom (realizedFunctor_comp SG SH f SK g Y.as.unop))) (by
      intro X Y a
      rcases a with ⟨a⟩
      apply Cat.Hom₂.ext
      ext x
      dsimp [realizedTransformation,SheafGroupoid.Operations.pseudofunctor,SheafGroupoid.Operations.functor,
        CategoryTheory.Functor.toPseudofunctor',pseudofunctorOfIsLocallyDiscrete]
      simp
      rw [CategoryTheory.eqToHom_map])

end Realization
end Functor
end SquareKit.SmoothNativeGroupoid

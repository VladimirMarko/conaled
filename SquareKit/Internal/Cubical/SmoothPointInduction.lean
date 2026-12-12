import SquareKit.Internal.Cubical.HomotopyEquivalences
import SquareKit.Internal.Cubical.PathFilling
import SquareKit.Internal.Cubical.SmoothPatchLift
import SquareKit.Internal.Cubical.SmoothPathLift
import SquareKit.Internal.Cubical.SmoothPointContraction

/-! Dependent extension on the point of a tree display by lifting the patch and inverse path. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W M : Ordinary.{u}} {π : A ⟶ W}
  {q : M ⟶ trees π} {B C : Context.{u}}

namespace IndexedTree

abbrev patchUnit (q : M ⟶ trees π) := Covered.unitMap (q ≫ baseMap π)

theorem inverseBase_zero (q : M ⟶ trees π) :
    (inverseBase q).atEnd false = patchUnit q ≫ patchBase q := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine (inverse_zero x.covers (atLabel q x.val)).trans ?_
  refine Total.ext rfl ?_
  refine Raw.patch_ext rfl ?_
  intro J k Y Z f hf hf' c hc
  exact congrArg Total.tree (label_move q x.val (f ≫ c.path) k).symm

theorem inverseBase_one (q : M ⟶ trees π) :
    (inverseBase q).atEnd true = Covered.forget M ≫ q := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact inverse_one x.covers (atLabel q x.val)

end IndexedTree

namespace Points

variable {p : B ⟶ C} {v : (trees π).obj here ⟶ C} {r : M.obj here ⟶ B}

abbrev inputs (q : M ⟶ trees π) := PatchInput.all (q ≫ baseMap π)

theorem patchLift_of_point (e : IsPullback (assemble r) q (arrow p) (assemble v))
    (b : (inputs q).obj here ⟶ B)
    (K : Line (atPoint (Covered.all M)) (δ B))
    (hb : b ≫ p = (patchBase q).app here ≫ v)
    (hK : K.Above (StageFilling.delta p) ((onLine (inverseBase q)).post (StageFilling.delta v)))
    (h₀ : (K.atEnd false).app here = (patchUnit q).app here ≫ b)
    (h₁ : (K.atEnd true).app here = (Covered.forget M).app here ≫ r) :
    Nonempty (PatchLift q) := by
  have w : assemble (P := inputs q) b ≫ arrow p = patchBase q ≫ assemble v := by
    rw [assemble_post, hb, assemble_pre]
  let a := e.lift _ _ w
  have ha : a ≫ q = patchBase q := e.lift_snd _ _ _
  have hr : a ≫ assemble r = assemble b := e.lift_fst _ _ _
  obtain ⟨T,ht,hx,hy⟩ := lift_line e (inverseBase q) K hK (a := patchUnit q ≫ a)
    (b := Covered.forget M)
    (by rw [h₀, Category.assoc, hr, assemble_pre]; rfl)
    (by rw [h₁, assemble_pre]; rfl) (by rw [inverseBase_zero, Category.assoc, ha]) (inverseBase_one q)
  refine ⟨⟨a, ha, T, ?_, hx, hy⟩⟩
  intro X I x s
  exact congrArg (fun L : Line (Covered.all M) (trees π) => L.val (X := X) (I := I) x s) ht

end Points
end SquareKit.Cubical.SmoothModes

namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf PatchInput
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W M : Ordinary.{u}} {π : A ⟶ W}
  {q : M ⟶ trees π} {B C : Context.{u}}
  {p : B ⟶ C} {v : (trees π).obj here ⟶ C} {r : M.obj here ⟶ B}

abbrev branch (q : M ⟶ trees π) (r : M.obj here ⟶ B) : (inputs q).obj here ⟶ B :=
  pick (q ≫ baseMap π) ≫ (Covered.forget M).app here ≫ r

abbrev stepLine (q : M ⟶ trees π) (v : (trees π).obj here ⟶ C) :
    Line (atPoint (inputs q)) (δ C) :=
  ((onLine (inverseBase q)).post (StageFilling.delta v)).reindex
    (StageFilling.delta (pick (q ≫ baseMap π)))

theorem step_unit (q : M ⟶ trees π) (v : (trees π).obj here ⟶ C) :
    (stepLine q v).reindex (StageFilling.delta ((patchUnit q).app here)) =
      (onLine (inverseBase q)).post (StageFilling.delta v) := by
  apply Line.ext
  intro X I x s
  exact congrArg (fun z => ((onLine (inverseBase q)).post (StageFilling.delta v)).val
    (X := X) (I := I) z s) (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_pick _) I) x)

theorem step_over (h : r ≫ p = q.app here ≫ v) :
    StageFilling.delta (branch q r) ≫ StageFilling.delta p = (stepLine q v).atEnd true := by
  change StageFilling.delta ((pick _ ≫ _ ≫ r) ≫ p) =
    StageFilling.delta (pick _ ≫ ((inverseBase q).atEnd true).app here ≫ v)
  rw [inverseBase_one, NatTrans.comp_app, Category.assoc, Category.assoc, h, Category.assoc]

def route (q : M ⟶ trees π) (v : (trees π).obj here ⟶ C) :
    PathAdjustment (StageFilling.delta ((patchUnit q).app here)) (stepLine q v) where
  first := (legLine _ false).post (StageFilling.delta ((patchBase q).app here ≫ v))
  second := (legLine _ true).post (StageFilling.delta ((patchBase q).app here ≫ v))
  begin_at := by
    change (legLine (q ≫ baseMap π) false).atEnd false ≫ StageFilling.delta ((patchBase q).app here ≫ v) =
      StageFilling.delta (pick _ ≫ ((inverseBase q).atEnd false).app here ≫ v)
    rw [legLine_begin, inverseBase_zero]
    rfl
  middle := by
    exact congrArg (· ≫ StageFilling.delta ((patchBase q).app here ≫ v)) (legLine_middle _)
  fixed_first := by
    rw [step_unit]
    refine Eq.trans (congrArg (fun L => Line.post L (StageFilling.delta ((patchBase q).app here ≫ v)))
      (legLine_unit _ false)) ?_
    change _ = Line.const (StageFilling.delta (((inverseBase q).atEnd false).app here ≫ v))
    rw [inverseBase_zero]
    rfl
  fixed_second := by
    rw [step_unit]
    refine Eq.trans (congrArg (fun L => Line.post L (StageFilling.delta ((patchBase q).app here ≫ v)))
      (legLine_unit _ true)) ?_
    change _ = Line.const (StageFilling.delta (((inverseBase q).atEnd false).app here ≫ v))
    rw [inverseBase_zero]
    rfl

theorem patchLift (e : IsPullback (assemble r) q (arrow p) (assemble v))
    {F : Composition (StageFilling.delta p)} (hF : F.Lawful) : Nonempty (PatchLift q) := by
  have h : r ≫ p = q.app here ≫ v := by
    apply (pointMode.adjunction.homEquiv M C).injective
    change assemble _ = assemble _
    rw [← assemble_post, ← assemble_pre]
    exact e.w
  obtain ⟨b,K,hb,hK,h₀,h₁⟩ := (route q v).lift hF (step_over h)
  apply patchLift_of_point e (b.app here) K
  · have hr : (route q v).second.atEnd true = StageFilling.delta ((patchBase q).app here ≫ v) := by
      change (legLine (q ≫ baseMap π) true).atEnd true ≫
        StageFilling.delta ((patchBase q).app here ≫ v) = _
      rw [legLine_end, Category.id_comp]
    exact NatTrans.congr_app (hb.trans hr) here
  · rw [step_unit] at hK
    exact hK
  · exact NatTrans.congr_app h₀ here
  · have h' : (patchUnit q).app here ≫ branch q r = (Covered.forget M).app here ≫ r := by
      unfold branch patchUnit
      rw [← Category.assoc, unit_pick, Category.id_comp]
    exact (NatTrans.congr_app h₁ here).trans h'


/-- The point of the leaf inclusion lifts against every map with a
chosen lawful composition on its constant image. The bottom map may
depend on the entire tree. -/
theorem lift (π : A ⟶ W) (a : A.obj here ⟶ B) (v : (trees π).obj here ⟶ C)
    (ha : a ≫ p = (includeLeaf π).app here ≫ v)
    {F : Composition (StageFilling.delta p)} (hF : F.Lawful) :
    ∃ t : (trees π).obj here ⟶ B, (includeLeaf π).app here ≫ t = a ∧ t ≫ p = v := by
  let q := display (arrow p) (assemble v)
  let r := label (arrow p) (assemble v)
  have e : IsPullback r q (arrow p) (assemble v) := display_square _ _
  let r₀ := (pointMode.adjunction.homEquiv _ _).symm r
  have er : assemble r₀ = r := (pointMode.adjunction.homEquiv _ _).apply_symm_apply _
  have e' : IsPullback (assemble r₀) q (arrow p) (assemble v) := er.symm ▸ e
  obtain ⟨R⟩ := patchLift e' hF
  have h := assemble_square (includeLeaf π) a v ha
  let g := e.lift _ _ h
  have hg : g ≫ q = includeLeaf π := e.lift_snd _ _ _
  have ht := Composition.pull_lawful (compose_lawful F hF) e
  let s := R.dependent.extend g hg ht
  have hs : includeLeaf π ≫ s = g := R.dependent.extend_leaf g hg ht
  have sq : s ≫ q = 𝟙 _ := R.dependent.extend_section g hg ht
  let t : (trees π).obj here ⟶ B := (pointMode.adjunction.homEquiv _ _).symm (s ≫ r)
  have et : assemble t = s ≫ r := (pointMode.adjunction.homEquiv _ _).apply_symm_apply _
  refine ⟨t, ?_, ?_⟩
  · apply (pointMode.adjunction.homEquiv A B).injective
    change assemble _ = assemble _
    rw [← assemble_pre, et, ← Category.assoc, hs]
    exact e.lift_fst _ _ _
  · apply (pointMode.adjunction.homEquiv (trees π) C).injective
    change assemble _ = assemble _
    rw [← assemble_post, et, Category.assoc, e.w, ← Category.assoc, sq, Category.id_comp]

end SquareKit.Cubical.SmoothModes.Points

/-! Native sections and the point recovery relative to the leaf inclusion. -/
namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {A W : Ordinary.{u}} {Γ Δ : Context.{u}} {B C : Context.{u}}

def fiberIso (Z : Family Γ) : Z ≅ fiberAt (StageFilling.delta (projection Z)) here where
  hom := {
    app x := TypeCat.ofHom fun z => ⟨⟨x.val,z⟩,rfl⟩
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro z
      exact Subtype.ext (totalMap_hom Z f z).symm }
  inv := {
    app x := TypeCat.ofHom fun z => by
      rcases x with @⟨I,x⟩
      rcases z with ⟨⟨y,b⟩,e⟩
      change y = x at e
      subst y
      exact b
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro z
      rcases x with @⟨I,x⟩
      rcases y with @⟨J,y⟩
      rcases f with ⟨k,h⟩
      change I ⟶ J at k
      change Γ.map k x = y at h
      subst y
      rcases z with ⟨⟨u,b⟩,e⟩
      change u = x at e
      subst u
      rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro z
    rcases x with @⟨I,x⟩
    rcases z with ⟨⟨y,b⟩,e⟩
    change y = x at e
    subst y
    rfl

theorem section_pair {Z : Family Γ} {t : Δ ⟶ total Z} {v : Δ ⟶ Γ}
    (h : t ≫ projection Z = v) :
    ∃ s : Term (reindex Z v), pair v s = t := by
  subst v
  exact ⟨(generic Z).reindex t, pair_eta t⟩

theorem pair_injective {Z : Family Γ} {v : Δ ⟶ Γ} {s t : Term (reindex Z v)}
    (h : pair v s = pair v t) : s = t := by
  apply Term.ext
  intro x
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h x.obj) x.val
  exact (Sigma.mk.inj e).2 |> eq_of_heq

theorem section_lift (π : A ⟶ W) (Z : Family ((trees π).obj here))
    {F : Filling Z} (hF : F.Lawful) (a : Term (reindex Z ((includeLeaf π).app here))) :
    ∃ t : Term Z, t.reindex ((includeLeaf π).app here) = a := by
  let G := StageFilling.constant (projection Z) (F.transport (fiberIso Z))
    (Filling.transport_lawful _ _ hF)
  obtain ⟨t,ht,hs⟩ := lift π (pair _ a) (𝟙 _) (p := projection Z)
    (Category.comp_id _).symm G.compose_lawful
  obtain ⟨b,rfl⟩ := section_pair hs
  exact ⟨b,pair_injective ht⟩

theorem extend_path (π : A ⟶ W) {Z : Family ((trees π).obj here)}
    {F : Filling Z} (hF : F.Lawful) (a b : Term Z)
    (ω : Term (reindex (homogeneousPath Z a b) ((includeLeaf π).app here))) :
    ∃ h : Term (homogeneousPath Z a b), h.reindex ((includeLeaf π).app here) = ω :=
  section_lift π _ (pathFilling_lawful _ (hF.reindex (projection (interval _))) a b) ω

variable {p : B ⟶ C}

abbrev base (p : B ⟶ C) : V p ⟶ C := (baseMap (StageFilling.delta p)).app here
abbrev treeFiber (p : B ⟶ C) : Family C := fiberAt (baseMap (StageFilling.delta p)) here
abbrev alongBase (p : B ⟶ C) : Family (V p) := reindex (treeFiber p) (base p)

def overBase (t : V p ⟶ V p) (ht : t ≫ base p = base p) : Term (alongBase p) where
  val x := ⟨t.app x.obj x.val, ConcreteCategory.congr_hom (NatTrans.congr_app ht x.obj) x.val⟩
  property {x y} f := by
    apply Subtype.ext
    exact (t.naturality_apply f.hom x.val).symm.trans (congrArg (t.app y.obj) f.map_val)

abbrev original (p : B ⟶ C) := overBase (𝟙 (V p)) (Category.id_comp (base p))

variable (G : Composition (StageFilling.delta p)) (hG : G.Lawful)
def returned (hG : G.Lawful) : Term (alongBase p) :=
  overBase (retract G hG ≫ j p) (by
    rw [Category.assoc]
    exact retract_over G hG)

theorem returned_leaf (hG : G.Lawful) :
    (returned G hG).reindex (j p) = (original p).reindex (j p) := by
  apply Term.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (show j p ≫ retract G hG ≫ j p = j p by rw [← Category.assoc, j_retract, Category.id_comp])
    x.obj) x.val

def leafRefl (hG : G.Lawful) :
    Term (reindex (homogeneousPath (alongBase p) (returned G hG) (original p)) (j p)) := by
  refine Term.map (pathReindexIso (reindex (alongBase p) (projection (interval (V p))))
    (returned G hG) (original p) (j p)).inv ?_
  change Term (homogeneousPath _ ((returned G hG).reindex (j p)) ((original p).reindex (j p)))
  rw [returned_leaf]
  exact homogeneousRefl _

theorem relative (hG : G.Lawful) :
    ∃ H : Term (homogeneousPath (alongBase p) (returned G hG) (original p)),
      H.reindex (j p) = leafRefl G hG := by
  let T := (G.onTrees hG).toStages (Composition.onTrees_lawful G hG)
  exact extend_path (StageFilling.delta p) ((T.lawful here).reindex (base p))
    (returned G hG) (original p) (leafRefl G hG)

def extendSection (π : A ⟶ W) (Z : Family ((trees π).obj here))
    {F : Filling Z} (hF : F.Lawful) (a : Term (reindex Z ((includeLeaf π).app here))) : Term Z :=
  (section_lift π Z hF a).choose

theorem extendSection_leaf (π : A ⟶ W) (Z : Family ((trees π).obj here))
    {F : Filling Z} (hF : F.Lawful) (a : Term (reindex Z ((includeLeaf π).app here))) :
    (extendSection π Z hF a).reindex ((includeLeaf π).app here) = a :=
  (section_lift π Z hF a).choose_spec

def recovery (hG : G.Lawful) :
    Term (homogeneousPath (alongBase p) (returned G hG) (original p)) :=
  (relative G hG).choose

theorem recovery_leaf (hG : G.Lawful) :
    (recovery G hG).reindex (j p) = leafRefl G hG :=
  (relative G hG).choose_spec

end SquareKit.Cubical.SmoothModes.Points

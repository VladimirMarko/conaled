import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SquareKit.StackificationUniversal
import Mathlib.Geometry.Manifold.Submersion
import Applications.Orbifolds.VerticalStack
import Applications.Orbifolds.OrbitCore

/-! Source lifting and comparison of strict and categorical pullbacks of actions. -/
noncomputable section
namespace Orbifolds.SourceLifts
open CategoryTheory Limits OrbitAtlas

variable {G H K L X Y Z W : Type} [Group G] [Group H] [Group K] [Group L]
variable {a : Action G X} {b : Action H Y} {c : Action K Z} {d : Action L W}

@[ext] structure Point (a : Action G X) where
  val : X

@[ext] structure Arrow (x y : Point a) where
  label : G
  hit : a.act label x.val = y.val

instance : Groupoid (Point a) where
  Hom := Arrow
  id _ := ⟨1,a.unit _⟩
  comp f g := ⟨g.label*f.label,by rw [a.mul,f.hit,g.hit]⟩
  inv f := ⟨f.label⁻¹,by rw [← f.hit,← a.mul,inv_mul_cancel,a.unit]⟩
  id_comp f := Arrow.ext (mul_one _)
  comp_id f := Arrow.ext (one_mul _)
  assoc f g h := Arrow.ext (mul_assoc _ _ _).symm
  inv_comp f := Arrow.ext (mul_inv_cancel _)
  comp_inv f := Arrow.ext (inv_mul_cancel _)

structure Map (a : Action G X) (b : Action H Y) where
  labels : G →* H
  points : X → Y
  target : ∀ g x, points (a.act g x) = b.act (labels g) (points x)

def Map.toFunctor (u : Map a b) : Point a ⥤ Point b where
  obj x := ⟨u.points x.val⟩
  map f := ⟨u.labels f.label,(u.target _ _).symm.trans (congrArg u.points f.hit)⟩
  map_id _ := Arrow.ext u.labels.map_one
  map_comp _ _ := Arrow.ext (u.labels.map_mul _ _)

variable (u : Map a c) (v : Map b c)

/-- The lifted target is free. The prescribed source and projected arrow are fixed. -/
theorem source_lift (h : Function.Surjective u.labels) (x : Point a) {z : Point c}
    (f : u.toFunctor.obj x ⟶ z) :
    ∃ y : Point a, ∃ g : x ⟶ y, u.points y.val = z.val ∧ u.labels g.label = f.label := by
  obtain ⟨l,hl⟩ := h f.label
  exact ⟨⟨a.act l x.val⟩,⟨l,rfl⟩,by rw [u.target,hl]; exact f.hit,hl⟩

/-- Check an ordinary matching square on points and on labels separately. -/
structure Matching (l : Map d a) (r : Map d b) : Prop where
  points : ∀ x, u.points (l.points x) = v.points (r.points x)
  labels : ∀ g, u.labels (l.labels g) = v.labels (r.labels g)
  matchPoint : ∀ x y, u.points x = v.points y → ∃! w, l.points w = x ∧ r.points w = y
  matchLabel : ∀ g h, u.labels g = v.labels h → ∃! k, l.labels k = g ∧ r.labels k = h

namespace Matching
variable {u v} {l : Map d a} {r : Map d b} (s : Matching u v l r)
include s

def compare : Point d ⥤ CategoricalPullback u.toFunctor v.toFunctor where
  obj x := ⟨l.toFunctor.obj x,r.toFunctor.obj x,
    ⟨⟨1,(c.unit _).trans (s.points _)⟩,⟨1,(c.unit _).trans (s.points _).symm⟩,
      Arrow.ext (one_mul _),Arrow.ext (one_mul _)⟩⟩
  map f := ⟨l.toFunctor.map f,r.toFunctor.map f,Arrow.ext (by
    change 1*u.labels (l.labels f.label) = v.labels (r.labels f.label)*1
    rw [one_mul,mul_one,s.labels])⟩
  map_id x := CategoricalPullback.hom_ext (l.toFunctor.map_id x) (r.toFunctor.map_id x)
  map_comp f g := CategoricalPullback.hom_ext (l.toFunctor.map_comp f g) (r.toFunctor.map_comp f g)

theorem unique_arrow {x y : Point d} (f : s.compare.obj x ⟶ s.compare.obj y) :
    ∃! g : x ⟶ y, s.compare.map g = f := by
  have h := congrArg Arrow.label f.w
  change 1*u.labels f.fst.label = v.labels f.snd.label*1 at h
  rw [one_mul,mul_one] at h
  obtain ⟨k,⟨hl,hr⟩,hk⟩ := s.matchLabel _ _ h
  have e : d.act k x.val = y.val := by
    apply (s.matchPoint _ _ (s.points y.val)).unique _ ⟨rfl,rfl⟩
    constructor
    · rw [l.target,hl]; exact f.fst.hit
    · rw [r.target,hr]; exact f.snd.hit
  refine ⟨⟨k,e⟩,CategoricalPullback.hom_ext (Arrow.ext hl) (Arrow.ext hr),?_⟩
  intro g hg
  apply Arrow.ext
  apply hk
  exact ⟨congrArg (fun z => z.fst.label) hg,congrArg (fun z => z.snd.label) hg⟩

def full : s.compare.FullyFaithful where
  preimage f := (s.unique_arrow f).choose
  map_preimage f := (s.unique_arrow f).choose_spec.1
  preimage_map _ := (s.unique_arrow _).unique (s.unique_arrow _).choose_spec.1 rfl

theorem covers (h : Function.Surjective u.labels) : s.compare.EssSurj := by
  constructor
  intro x
  obtain ⟨y,g,e,hg⟩ := source_lift u h x.fst x.iso.hom
  obtain ⟨w,⟨hl,hr⟩,_⟩ := s.matchPoint y.val x.snd.val e
  let i : x.fst ⟶ l.toFunctor.obj ⟨w⟩ := ⟨g.label,g.hit.trans hl.symm⟩
  let j : x.snd ⟶ r.toFunctor.obj ⟨w⟩ := ⟨1,(b.unit _).trans hr.symm⟩
  refine ⟨⟨w⟩,⟨(CategoricalPullback.mkIso (x := x) (y := s.compare.obj ⟨w⟩)
    ⟨i,Groupoid.inv i,Groupoid.comp_inv i,Groupoid.inv_comp i⟩
    ⟨j,Groupoid.inv j,Groupoid.comp_inv j,Groupoid.inv_comp j⟩ ?_).symm⟩⟩
  apply Arrow.ext
  change 1*u.labels g.label = v.labels 1*x.iso.hom.label
  rw [hg,map_one]

def comparison (h : Function.Surjective u.labels) :
    Point d ≌ CategoricalPullback u.toFunctor v.toFunctor := by
  letI := s.full.faithful
  letI := s.full.full
  letI := s.covers h
  letI : s.compare.IsEquivalence := {}
  exact s.compare.asEquivalence


/-- Restriction to matching representatives is an equivalence on functors and
natural transformations. The inverse transports any operation on representatives. -/
def descent (h : Function.Surjective u.labels) (E : Type*) [Category E] :
    (CategoricalPullback u.toFunctor v.toFunctor ⥤ E) ≌ (Point d ⥤ E) :=
  (s.comparison h).symm.congrLeft

theorem detect (h : Function.Surjective u.labels) {E : Type*} [Category E]
    {P Q : CategoricalPullback u.toFunctor v.toFunctor ⥤ E} (α β : P ⟶ Q)
    (e : ∀ x, α.app (s.compare.obj x) = β.app (s.compare.obj x)) : α = β :=
  (s.descent h E).functor.map_injective (NatTrans.ext (funext e))

variable {E : Type*} [Category E] {P Q T : CategoricalPullback u.toFunctor v.toFunctor ⥤ E}

/-- In particular P and Q can be the two paths around a change-of-parameters
square. Only their restrictions must be compared. -/
def descendIso (h : Function.Surjective u.labels) (i : s.compare ⋙ P ≅ s.compare ⋙ Q) :
    P ≅ Q := (s.descent h E).functor.preimageIso i

theorem descendIso_app (h : Function.Surjective u.labels)
    (i : s.compare ⋙ P ≅ s.compare ⋙ Q) (x : Point d) :
    (s.descendIso h i).hom.app (s.compare.obj x) = i.hom.app x :=
  NatTrans.congr_app ((s.descent h E).functor.map_preimage i.hom) x

theorem descendIso_trans (h : Function.Surjective u.labels)
    (i : s.compare ⋙ P ≅ s.compare ⋙ Q) (j : s.compare ⋙ Q ≅ s.compare ⋙ T) :
    s.descendIso h (i ≪≫ j) = s.descendIso h i ≪≫ s.descendIso h j := by
  apply Iso.ext
  apply s.detect h
  intro x
  rw [Iso.trans_hom,NatTrans.comp_app,s.descendIso_app,s.descendIso_app,s.descendIso_app]
  rfl

end Matching
end Orbifolds.SourceLifts

namespace Orbifolds.SourceLifts
open CategoryTheory Limits

variable {A B C : Type*} [Category A] [Category B] [Category C]
variable (F : A ⥤ C) (H : B ⥤ C)

/-- The equality is data only in Prop. At a strict object the square on
arrows is exactly equality after endpoint transport. -/
def Strict : ObjectProperty (CategoricalPullback F H) :=
  fun x => ∃ e : F.obj x.fst = H.obj x.snd, x.iso = eqToIso e

/-- Pointwise, so this applies on any patch supporting a source lift. -/
theorem absorb (x : CategoricalPullback F H) (y : A) (i : x.fst ≅ y)
    (e : F.obj y = H.obj x.snd) (h : F.map i.hom ≫ eqToHom e = x.iso.hom) :
    ∃ z : (Strict F H).FullSubcategory,
      Nonempty (x ≅ z.obj) := by
  refine ⟨⟨⟨y,x.snd,eqToIso e⟩,e,rfl⟩,
    ⟨CategoricalPullback.mkIso i (Iso.refl _) ?_⟩⟩
  exact h.trans (by simp)

/-- No coherent choice of source lifts is required. -/
def strictification
    (lift : ∀ x z (u : F.obj x ≅ z), ∃ y, ∃ i : x ≅ y,
      ∃ e : F.obj y = z, F.map i.hom ≫ eqToHom e = u.hom) :
    (Strict F H).FullSubcategory ≌ CategoricalPullback F H := by
  letI : (Strict F H).ι.EssSurj := by
    constructor
    intro x
    obtain ⟨y,i,e,h⟩ := lift _ _ x.iso
    obtain ⟨z,⟨j⟩⟩ := absorb F H x y i e h
    exact ⟨z,⟨j.symm⟩⟩
  letI : (Strict F H).ι.IsEquivalence := {}
  exact (Strict F H).ι.asEquivalence


theorem lift_isos {G H X Y : Type} [Group G] [Group H] {a : OrbitAtlas.Action G X}
    {b : OrbitAtlas.Action H Y} (u : Map a b) (h : Function.Surjective u.labels)
    (x : Point a) (z : Point b) (f : u.toFunctor.obj x ≅ z) :
    ∃ y, ∃ i : x ≅ y, ∃ e : u.toFunctor.obj y = z,
      u.toFunctor.map i.hom ≫ eqToHom e = f.hom := by
  obtain ⟨y,g,hy,hg⟩ := source_lift u h x f.hom
  have e : u.toFunctor.obj y = z := Point.ext hy
  refine ⟨y,⟨g,Groupoid.inv g,Groupoid.comp_inv g,Groupoid.inv_comp g⟩,e,?_⟩
  have aux {p q : Point b} (e : p = q) : (eqToHom e).label = 1 := by subst q; rfl
  apply Arrow.ext
  change (eqToHom e).label * u.labels g.label = f.hom.label
  rw [aux,hg,one_mul]

open Manifold
open scoped ContDiff Manifold
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Source comparison in projection coordinates. E records a lower
arrow, U the prescribed source velocity, V the missing fibre velocity. -/
def source (t : E × U × V) : E × U := (t.1,t.2.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem source_onto : Function.Surjective (source (E := E) (U := U) (V := V)) :=
  fun p => ⟨(p.1,p.2,0),rfl⟩

theorem source_submersion (t : E × U × V) :
    IsSubmersionAt 𝓘(ℝ,E × U × V) 𝓘(ℝ,E × U) ∞ source t := by
  refine IsSubmersionAt.mk_of_continuousAt (by unfold source; fun_prop)
    (ContinuousLinearEquiv.prodAssoc ℝ E U V).symm (chartAt _ t) (chartAt _ (source t))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
  exact fun _ _ => rfl

/-- Differentiate the projection itself. Combining base and velocity
in each slot restores the same normal form at the next depth. -/
theorem iterate_source (t v : E × U × V) :
    let p := source t
    let w := fderiv ℝ source t v
    ((p.1,w.1),(p.2,w.2)) = source ((t.1,v.1),(t.2.1,v.2.1),(t.2.2,v.2.2)) := by
  let L := (ContinuousLinearMap.fst ℝ E (U × V)).prod
    ((ContinuousLinearMap.fst ℝ U V).comp (ContinuousLinearMap.snd ℝ E (U × V)))
  have h : fderiv ℝ source t = L := L.hasFDerivAt.fderiv
  dsimp only
  rw [h]
  rfl

end Orbifolds.SourceLifts

namespace Orbifolds.SourceLifts
open Filter Set Manifold
open scoped Manifold ContDiff Topology

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [TopologicalSpace N]
 [ChartedSpace E M] [ChartedSpace F N]
 {s : M → N} {x : M}

/-- Move the source in a chart while retaining the complementary coordinate.
The same formula works for every nearby arrow. -/
theorem local_split (h : IsSubmersionAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ s x) :
    ∃ σ : M × N → M, (∀ᶠ u in 𝓝 (x,s x), ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,E) ∞ σ u) ∧
      (∀ᶠ z in 𝓝 x, σ (z,s z) = z) ∧ ∀ᶠ u in 𝓝 (x,s x), s (σ u) = u.2 := by
  let a := h.domChart
  let b := h.codChart
  let P := h.equiv
  let k := fun u : M × N => P.symm (b u.2,(P (a u.1)).2)
  have ha : x ∈ a.source := h.mem_domChart_source
  have hb : s x ∈ b.source := h.mem_codChart_source
  have proj (z) (hz : z ∈ a.source) : b (s z) = (P (a z)).1 := by
    have eq : b (s (a.symm (a z))) = (P (a z)).1 :=
      h.writtenInCharts (by rw [OpenPartialHomeomorph.extend_target']; exact ⟨_,a.map_source hz,rfl⟩)
    rwa [a.left_inv hz] at eq
  have same (z) (hz : z ∈ a.source) : k (z,s z) = a z := by
    change P.symm (b (s z),_) = _
    rw [proj z hz]
    exact P.symm_apply_apply _
  have ak : k (x,s x) ∈ a.target := (same x ha).symm ▸ a.map_source ha
  have dk (z y) (hz : z ∈ a.source) (hv : y ∈ b.source) :
      ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,E) ∞ k (z,y) := by
    have da := contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hz
    have db := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hv
    have d := (contDiff_snd.comp P.contDiff).contMDiff.contMDiffAt.comp z da
    have d1 : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,h.complement) ∞
        (fun u : M × N => (P (a u.1)).2) (z,y) := d.comp (f := Prod.fst) (z,y) contMDiffAt_fst
    exact P.symm.contDiff.contMDiff.contMDiffAt.comp _
      ((db.comp (z,y) contMDiffAt_snd).prodMk_space d1)
  have near := (dk x (s x) ha hb).continuousAt (a.open_target.mem_nhds ak)
  refine ⟨a.symm ∘ k, ?_, ?_, ?_⟩
  · filter_upwards [near,continuous_fst.continuousAt (a.open_source.mem_nhds ha),
      continuous_snd.continuousAt (b.open_source.mem_nhds hb)] with u hu hz hv
    exact (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hu).comp _
      (dk u.1 u.2 hz hv)
  · filter_upwards [a.open_source.mem_nhds ha] with z hz
    exact (congrArg a.symm (same z hz)).trans (a.left_inv hz)
  · filter_upwards [near,
      continuous_snd.continuousAt (b.open_source.mem_nhds hb)] with u hu hv
    apply b.injOn (h.source_subset_preimage_source (a.map_target hu)) hv
    rw [proj _ (a.map_target hu),a.right_inv hu]
    exact congrArg Prod.fst (P.apply_symm_apply _)

section Iteration
variable {H K : Type} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace K Y]
    [IsManifold I 1 X] [IsManifold J 1 Y]

/-- A section germ with smoothness on a neighbourhood on both sides. -/
def SplitsNear (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (f : X → Y) (g : Y → X) (y : Y) : Prop :=
  ∀ᶠ z in 𝓝 y, ContMDiffAt J I ∞ g z ∧ ContMDiffAt I J ∞ f (g z) ∧ f (g z) = z

/-- Prolong a local section over every tangent vector at the specified base. -/
theorem SplitsNear.tangent {f : X → Y} {g : Y → X} {v : TangentBundle J Y}
    (h : SplitsNear I J f g v.proj) :
    SplitsNear I.tangent J.tangent (tangentMap I J f) (tangentMap J I g) v := by
  obtain ⟨U,hU,ho,hv⟩ := mem_nhds_iff.mp h
  have cp : Continuous (fun w : TangentBundle J Y => w.proj) :=
    FiberBundle.continuous_proj F (TangentSpace J)
  filter_upwards [cp.continuousAt (ho.mem_nhds hv)] with w hw
  obtain ⟨dg,df,_⟩ := hU hw
  refine ⟨dg.contMDiffAt_tangentMap (by simp),df.contMDiffAt_tangentMap (by simp),?_⟩
  have d := dg.mdifferentiableAt (by simp)
  have d' := df.mdifferentiableAt (by simp)
  have u : UniqueMDiffWithinAt J U w.proj := ho.uniqueMDiffOn _ hw
  rw [← tangentMap_comp_at w d' d, ← tangentMapWithin_eq_tangentMap u (d'.comp _ d),
    tangentMapWithin_congr (f := f ∘ g) (f₁ := id) (fun z hz => (hU hz).2.2) w hw,
    tangentMapWithin_eq_tangentMap u mdifferentiableAt_id,tangentMap_id]
  rfl
end Iteration

theorem split_through (h : IsSubmersionAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ s x) :
    ∃ τ : N → M, τ (s x) = x ∧ SplitsNear 𝓘(ℝ,E) 𝓘(ℝ,F) s τ (s x) := by
  obtain ⟨σ,dσ,left,right⟩ := local_split h
  let τ := fun y => σ (x,y)
  have e : τ (s x) = x := left.self_of_nhds
  have dt : ∀ᶠ y in 𝓝 (s x), ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ τ y := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually dσ] with y dy
    exact dy.comp (f := fun y => (x,y)) y (contMDiffAt_const.prodMk contMDiffAt_id)
  have near : ∀ᶠ y in 𝓝 (s x), τ y ∈ h.domChart.source :=
    dt.self_of_nhds.continuousAt (h.domChart.open_source.mem_nhds (e.symm ▸ h.mem_domChart_source))
  refine ⟨τ,e,?_⟩
  filter_upwards [dt,near,(continuous_const.prodMk continuous_id).continuousAt.eventually right]
    with y dy hy he
  exact ⟨dy,(h.contMDiffOn _ hy).contMDiffAt (h.domChart.open_source.mem_nhds hy),he⟩


theorem lift_velocity (h : IsSubmersionAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ s x) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) s x) := by
  obtain ⟨τ,e,hτ⟩ := split_through h
  have eq : s ∘ τ =ᶠ[𝓝 (s x)] id := hτ.mono fun _ hz => hz.2.2
  obtain ⟨dτ,ds,_⟩ := hτ.self_of_nhds
  have H := eq.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))
  rw [mfderiv_comp _ (ds.mdifferentiableAt (by simp)) (dτ.mdifferentiableAt (by simp)),mfderiv_id] at H
  rw [← e]
  exact fun v => ⟨_, DFunLike.congr_fun H v⟩

end Orbifolds.SourceLifts

namespace Orbifolds.SourceLifts
open CategoryTheory Opposite Limits SquareKit
open scoped CategoryTheory.Pseudofunctor.StrongTrans

open StackDescentTransformation

universe u v w t
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F B : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,t}} {η : F ⟶ B}

/-- Compare presentations fibrewise. Only the strict representatives
are identified with the source. The target can also contain glued objects. -/
structure Chart (η : F ⟶ B) (X : C) where
  left : Cat.{w,t}
  right : Cat.{w,t}
  base : Cat.{w,t}
  p : left ⥤ base
  q : right ⥤ base
  model : F.obj (.mk (op X)) ≌ (Strict p q).FullSubcategory
  present : CategoricalPullback p q ⥤ B.obj (.mk (op X))
  faithful : present.FullyFaithful
  triangle : (model.functor ⋙ (Strict p q).ι) ⋙ present ≅ component η X

variable (A : ∀ X, Chart η X)

/-- On a cover, trivialize both legs, display the base isomorphism,
and lift it at its prescribed source, allowing the cover to be refined. -/
def LocalLifts (J : GrothendieckTopology C) : Prop :=
  ∀ (X : C) (b : B.obj (.mk (op X))), ∃ (Y : C) (f : Y ⟶ X),
    Sieve.ofArrows _ (fun _ : Unit => f) ∈ J X ∧
    ∃ x : CategoricalPullback (A Y).p (A Y).q,
      Nonempty ((A Y).present.obj x ≅ (B.map f.op.toLoc).toFunctor.obj b) ∧
      ∃ y, ∃ i : x.fst ≅ y, ∃ e : (A Y).p.obj y = (A Y).q.obj x.snd,
        (A Y).p.map i.hom ≫ eqToHom e = x.iso.hom

def Chart.full {X : C} (a : Chart η X) : (component η X).FullyFaithful :=
  ((a.model.fullyFaithfulFunctor.comp (Strict a.p a.q).fullyFaithfulι).comp
    a.faithful).ofIso a.triangle

theorem generate (h : LocalLifts A J) : StackLocalGeneration.LocallyGenerating J η := by
  intro X b
  obtain ⟨Y,f,hf,x,⟨t⟩,y,i,e,hi⟩ := h X b
  obtain ⟨z,⟨j⟩⟩ := absorb _ _ x y i e hi
  let a := A Y
  let k := a.model.inverse.obj z
  exact ⟨Y,f,hf,k,⟨(a.triangle.app k).symm ≪≫
    ((Strict a.p a.q).ι ⋙ a.present).mapIso (a.model.counitIso.app z) ≪≫
    a.present.mapIso j.symm ≪≫ t⟩⟩

def stackDescent [HasPullbacks C] (h : LocalLifts A J)
    (T : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,t}) [T.IsStack J] :
    (B ⟶ T) ≌ (F ⟶ T) :=
  StackificationUniversal.universalEquivalence (fun X => (A X).full) (generate A h) T

def stackFibres (h : LocalLifts A J) [F.IsStack J] [B.IsPrestack J] (X : C) :
    F.obj (.mk (op X)) ≌ B.obj (.mk (op X)) :=
  StackificationUniversal.alreadyStackEquivalence (fun U => (A U).full) (generate A h) X

/-- For split sources it suffices to trivialize the two legs locally.
No naturality of the chosen lifts or of the trivializations is input. -/
theorem of_local_models
    (rep : ∀ (X : C) (b : B.obj (.mk (op X))), ∃ (Y : C) (f : Y ⟶ X),
      Sieve.ofArrows _ (fun _ : Unit => f) ∈ J X ∧
      ∃ x : CategoricalPullback (A Y).p (A Y).q,
        Nonempty ((A Y).present.obj x ≅ (B.map f.op.toLoc).toFunctor.obj b))
    (lift : ∀ Y x z (u : (A Y).p.obj x ≅ z),
      ∃ y, ∃ i : x ≅ y, ∃ e : (A Y).p.obj y = z, (A Y).p.map i.hom ≫ eqToHom e = u.hom) :
    LocalLifts A J := by
  intro X b
  obtain ⟨Y,f,hf,x,hx⟩ := rep X b
  exact ⟨Y,f,hf,x,hx,lift Y _ _ x.iso⟩

end Orbifolds.SourceLifts

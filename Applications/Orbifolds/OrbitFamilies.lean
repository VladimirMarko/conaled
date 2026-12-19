import SquareKit.SheafGroupoidChartTensor
import Applications.Orbifolds.OrbitCore
import SquareKit.SmoothLocallyConstantGroup
import SquareKit.SheafGroupoidAction

/-! Real-point families of mixed arrows on the smooth open site. Smoothness
is tested on plots. The underlying function sheaf admits nonsmooth sections. -/
noncomputable section
namespace Orbifolds.OrbitAtlas.Observed
open CategoryTheory Opposite SquareKit SmoothOpenSite SmoothPresentationSite SheafGroupoid Corner
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Pt (U : Siteᵒᵖ) := op (free 0) ⟶ U.unop
/-- All functions on the real points, with restriction by precomposition. -/
def data (X : Type) : Siteᵒᵖ ⥤ Type where
  obj U := Pt U → X
  map k := ↾fun s t => s (t ≫ k.unop)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

theorem sheaf (X : Type) : Presheaf.IsSheaf SmoothOpenSite.topology (data X) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro U s hs b hb
  have incl (x : op (free 0) ⟶ U) : s x := by
    obtain ⟨V,f,h,y,rfl⟩ := realPoint_lift s hs x
    exact s.downward_closed h y
  refine ⟨fun x => b x (incl x) (𝟙 _),?_,?_⟩
  · intro V f h
    funext x
    have e := hb (𝟙 _) x (incl (x ≫ f)) h (Category.id_comp _)
    simpa [data] using congrFun e (𝟙 _)
  · intro z hz
    funext x
    simpa [data] using congrFun (hz x (incl x)) (𝟙 _)

def obj (X : Type) : Sheaf SmoothOpenSite.topology Type := ⟨data X,sheaf X⟩

variable {H X : Type} [Group H] [TopologicalSpace X]
def labels (H : Type) [Group H] : Siteᵒᵖ ⥤ GrpCat where
  obj U := GrpCat.of (Pt U → H)
  map k := GrpCat.ofHom {
    toFun := fun s t => s (t ≫ k.unop)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

def group (H : Type) [Group H] : Sheaf SmoothOpenSite.topology GrpCat :=
  ⟨labels H,(Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget GrpCat)).2 (sheaf H)⟩

def action (a : Action H X) : SheafActionQuotient.Action (group H) (obj X) where
  act _ g x := fun t => a.act (g t) (x t)
  one_act _ _ := funext fun _ => a.unit _
  mul_act _ _ _ _ := funext fun _ => a.mul _ _ _
  natural _ _ _ := rfl

def projection (A : Atlas X) : obj (Point A) ⟶ obj X :=
  ⟨{app _ := ↾fun x t => (x t).val, naturality _ _ _ := rfl}⟩

theorem surj (A : Atlas X) (U : Siteᵒᵖ) : Function.Surjective ((projection A).hom.app U) :=
  fun x => ⟨fun t => ⟨(A.cover (x t)).choose,x t,(A.cover (x t)).choose_spec⟩,rfl⟩

abbrev ambient (a : Action H X) := SheafGroupoidAction.operations (action a)
abbrev chart (a : Action H X) (A : Atlas X) :=
  Chart.canonical (ambient a) (projection A) (projection A)
abbrev bridge (a : Action H X) (A B : Atlas X) :=
  mixed (chart a A) (chart a B) (surj B)


variable {A B C D : Atlas X} {a : Action H X} {U : Siteᵒᵖ}
    {x : Pt U → Point A} {y : Pt U → Point B} {z : Pt U → Point C}
    {u : Pt U → Point D}

def atChart (a : Action H X) (x : Pt U → Point A) :
    (chart a A).atlasOperations.Section U := ⟨x⟩

abbrev underlying (a : Action H X) (x : Pt U → Point A) :=
  down (chart a A) (atChart a x)

/-- A right principal fibre takes arrows in the reverse direction. -/
def send (f : ∀ t, Bridge a (x t) (y t)) : underlying a y ⟶ underlying a x :=
  ((ambient a).sectionArrowEquiv _ _).symm
    ⟨(fun t => (f t).label⁻¹,fun t => (y t).val),rfl,funext fun t => (f t).reverse.receipt⟩

theorem read (f : ∀ t, Bridge a (x t) (y t)) :
    sectionEquiv (send f).map =
      (show (ambient a).arrows.obj.obj U from (fun t => (f t).label⁻¹,fun t => (y t).val)) :=
  congrArg Subtype.val (((ambient a).sectionArrowEquiv _ _).apply_symm_apply _)

def recover (f : underlying a y ⟶ underlying a x) (t : Pt U) : Bridge a (x t) (y t) :=
  let e := (ambient a).sectionArrowEquiv _ _ f
  (show Bridge a (y t) (x t) from
    ⟨e.val.1 t,by
      have s : e.val.2 t = (y t).val := congrFun e.property.1 t
      rw [← s]
      exact congrFun e.property.2 t⟩).reverse

def arrows (a : Action H X) (x : Pt U → Point A) (y : Pt U → Point B) :
    (∀ t, Bridge a (x t) (y t)) ≃ (underlying a y ⟶ underlying a x) where
  toFun := send
  invFun := recover
  left_inv f := by
    funext t
    apply Bridge.ext
    change ((sectionEquiv (send f).map).1 t)⁻¹ = _
    rw [read]
    exact inv_inv _
  right_inv f := by
    apply Operations.Arrow.ext
    apply sectionEquiv.injective
    rw [read]
    apply Prod.ext
    · funext t
      exact inv_inv _
    · exact ((ambient a).sectionArrowEquiv _ _ f).property.1.symm

theorem compose (f : ∀ t, Bridge a (x t) (y t)) (g : ∀ t, Bridge a (y t) (z t)) :
    send (fun t => (f t).thenTo (g t)) = send g ≫ send f := by
  apply Operations.Arrow.ext
  apply sectionEquiv.injective
  rw [read]
  let k := Limits.pullback.lift (send g).map (send f).map
    ((send g).target.trans (send f).source.symm)
  change _ = sectionEquiv (k ≫ (ambient a).comp)
  have left := congrArg (sectionEquiv (U := U)) (Limits.pullback.lift_fst
    (send g).map (send f).map ((send g).target.trans (send f).source.symm))
  have right := congrArg (sectionEquiv (U := U)) (Limits.pullback.lift_snd
    (send g).map (send f).map ((send g).target.trans (send f).source.symm))
  rw [sectionEquiv_comp,read] at left right
  rw [sectionEquiv_comp]
  change _ = ((fun t => (((Limits.pullback.snd (ambient a).target (ambient a).source).hom.app U
    (sectionEquiv k)).1 t) * (((Limits.pullback.fst (ambient a).target (ambient a).source).hom.app U
    (sectionEquiv k)).1 t)),((Limits.pullback.fst (ambient a).target (ambient a).source).hom.app U
    (sectionEquiv k)).2)
  rw [left,right]
  exact Prod.ext (funext fun t => mul_inv_rev _ _) rfl


open Bibundle Bundle

def legs (a : Action H X) (x : Pt U → Point A) (y : Pt U → Point B) :
    (∀ t, Bridge a (x t) (y t)) ≃ Leg (bridge a A B) (atChart a x) (atChart a y) :=
  (arrows a x y).trans (Corner.regular _ _)

def tensorLegs (a : Action H X) (B : Atlas X) (x : Pt U → Point A) (z : Pt U → Point C) :
    (∀ t, Bridge a (x t) (z t)) ≃
    Leg (tensor (bridge a A B) (bridge a B C)) (atChart a x) (atChart a z) :=
  (arrows a x z).trans (Corner.balanced (chart a A) (chart a B) (surj B)
    (chart a C) (surj C) (atChart a x) (atChart a z))

theorem joined (f : ∀ t, Bridge a (x t) (y t)) (g : ∀ t, Bridge a (y t) (z t)) :
    pair (bridge a A B) (bridge a B C) (s := atChart a x) (t := atChart a y) (u := atChart a z)
      (legs a x y f) (legs a y z g) =
    tensorLegs a B x z (fun t => (f t).thenTo (g t)) := by
  have e := Corner.product (chart a A) (chart a B) (surj B) (chart a C) (surj C)
    (atChart a x) (atChart a y) (atChart a z) (send f) (send g)
  exact e.trans (((Corner.balanced_apply (chart a A) (chart a B) (surj B)
    (chart a C) (surj C) (atChart a x) (atChart a z) (send g ≫ send f)).symm).trans
    (congrArg (Corner.balanced (chart a A) (chart a B) (surj B)
      (chart a C) (surj C) (atChart a x) (atChart a z)) (compose f g).symm))
theorem reassociate (f : ∀ t, Bridge a (x t) (y t)) (g : ∀ t, Bridge a (y t) (z t))
    (h : ∀ t, Bridge a (z t) (u t)) :
    (associator (bridge a A B) (bridge a B C) (bridge a C D)).hom.hom.app
      (Bundle.point (chart a D).atlasOperations (chart a A).atlasOperations.objects
        (atSection (atChart a x)) (atChart a u))
      (pair (tensor (bridge a A B) (bridge a B C)) (bridge a C D)
        (s := atChart a x) (t := atChart a z) (u := atChart a u)
        (tensorLegs a B x z (fun t => (f t).thenTo (g t))) (legs a z u h)) =
    pair (bridge a A B) (tensor (bridge a B C) (bridge a C D))
      (s := atChart a x) (t := atChart a y) (u := atChart a u)
      (legs a x y f) (tensorLegs a C y u (fun t => (g t).thenTo (h t))) := by
  exact Corner.balanced_triple (chart a A) (chart a B) (surj B) (chart a C) (chart a D)
    (surj C) (surj D) (atChart a x) (atChart a y) (atChart a z) (atChart a u)
    (send f) (send g) (send h) _ _ (compose f g) (compose g h)

theorem send_id (a : Action H X) (x : Pt U → Point A) :
    send (fun t => Bridge.id a (x t)) = 𝟙 (underlying a x) := by
  apply Operations.Arrow.ext
  apply sectionEquiv.injective
  rw [read]
  change _ = sectionEquiv (((underlying a x).represent _).map ≫ (ambient a).unit)
  rw [sectionEquiv_comp]
  unfold Operations.Section.represent
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (funext fun _ => inv_one) rfl

def same (a : Action H X) (x y : Pt U → Point A) :
    (∀ t, Bridge a (x t) (y t)) ≃ (atChart a y ⟶ atChart a x) :=
  (arrows a x y).trans (full (chart a A) _ _).symm

theorem same_unit (a : Action H X) (x : Pt U → Point A) :
    same a x x (fun t => Bridge.id a (x t)) = 𝟙 _ := by
  apply (full (chart a A) _ _).injective
  exact ((full (chart a A) _ _).apply_symm_apply _).trans
    ((send_id a x).trans (ident (chart a A) (atChart a x)).symm)

theorem changes {V : Siteᵒᵖ} (k : U ⟶ V) (f : ∀ t, Bridge a (x t) (y t)) :
    ((ambient a).sectionRestriction k).map (send f) =
      send (x := fun t : Pt V => x (t ≫ k.unop)) (y := fun t : Pt V => y (t ≫ k.unop))
        (fun t => f (t ≫ k.unop)) := by
  apply Operations.Arrow.ext
  apply sectionEquiv.injective
  change sectionEquiv (Operations.SectionArrow.restrict _ k (send f)).map = _
  rw [Operations.SectionArrow.restrict_map,sectionEquiv_naturality,read,read]
  rfl

theorem unit_right (f : ∀ t, Bridge a (x t) (y t)) :
    (rightUnitor (bridge a A B)).hom.hom.app
      (Bundle.point (chart a B).atlasOperations (chart a A).atlasOperations.objects
        (atSection (atChart a x)) (atChart a y))
      (pair (bridge a A B) (identity (chart a B).atlasOperations)
        (s := atChart a x) (t := atChart a y) (u := atChart a y)
        (legs a x y f) (identityPoint (atChart a y))) =
    legs a x y (fun t => (f t).thenTo (Bridge.id a (y t))) := by
  simp only [Bridge.right]
  exact rightUnitor_identityPoint _ _ _ _

theorem unit_left (f : ∀ t, Bridge a (x t) (y t)) :
    (leftUnitor (bridge a A B)).hom.hom.app
      (Bundle.point (chart a B).atlasOperations (chart a A).atlasOperations.objects
        (atSection (atChart a x)) (atChart a y))
      (pair (identity (chart a A).atlasOperations) (bridge a A B)
        (s := atChart a x) (t := atChart a x) (u := atChart a y)
        (identityPoint (atChart a x)) (legs a x y f)) =
    legs a x y (fun t => (Bridge.id a (x t)).thenTo (f t)) := by
  simp only [Bridge.left]
  exact leftUnitor_identityPoint _ _ _ _

end Orbifolds.OrbitAtlas.Observed

namespace Orbifolds.OrbitAtlas.Observed
open CategoryTheory SquareKit SmoothPresentationSite SheafGroupoid Corner
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {H X : Type} [Group H] [TopologicalSpace X]
    {A B C : Atlas X} {a : Action H X} {U : Siteᵒᵖ}
    {x : Pt U → Point A} {y : Pt U → Point B} {z : Pt U → Point C}

/-- Test smoothness of the actual tensor at a family of real points.
The chart tests are additional data on the underlying functions. -/
theorem tensor_plot {E : Type} [TopologicalSpace E] (t : E) (k : E → Pt U)
    (L : (E → H) → Prop) (P : (E → X) → Prop)
    (mul : ∀ g h, L g → L h → L (fun s => g s * h s))
    (f : ∀ t, Bridge a (x t) (y t)) (g : ∀ t, Bridge a (y t) (z t))
    (hv : PairPlot t L P (fun s => (⟨x (k s),z (k s),y (k s),f (k s),g (k s)⟩ :
      Chain a A B C))) :
    ArrowPlot t L P (fun s => (⟨x (k s),z (k s),(tensorLegs a B x z).symm
      (pair (bridge a A B) (bridge a B C) (s := atChart a x) (t := atChart a y)
        (u := atChart a z) (legs a x y f) (legs a y z g)) (k s)⟩ : Total a A C)) := by
  have e := (congrArg (tensorLegs a B x z).symm (joined f g)).trans
    ((tensorLegs a B x z).symm_apply_apply _)
  rw [e]
  exact multiply_plot t L P mul _ hv
end Orbifolds.OrbitAtlas.Observed

namespace Orbifolds.OrbitAtlas.Observed
open CategoryTheory SquareKit SmoothPresentationSite SheafGroupoid Corner Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {H X : Type} [Group H] [TopologicalSpace X]
    {A B : Atlas X} {a : Action H X} {U : Siteᵒᵖ}
    {x x' : Pt U → Point A} {y y' : Pt U → Point B}

theorem right_action (f : ∀ t, Bridge a (x t) (y t)) (g : ∀ t, Bridge a (y t) (y' t)) :
    (bridge a A B).right.act (atSection (atChart a x)) (same a y y' g) (legs a x y f) =
      legs a x y' (fun t => (f t).thenTo (g t)) := by
  have e : lower (chart a B) (same a y y' g) = send g :=
    (full (chart a B) (atChart a y') (atChart a y)).apply_symm_apply _
  change (Bibundle.identity (ambient a)).right.act (atSection (underlying a x))
    (lower (chart a B) (same a y y' g)) (express (send f)) =
      express (send (fun t => (f t).thenTo (g t)))
  rw [e,compose]
  exact ((Bibundle.identity (ambient a)).right.act_comp _ _ _ _).symm

theorem left_action (g : ∀ t, Bridge a (x' t) (x t)) (f : ∀ t, Bridge a (x t) (y t)) :
    (bridge a A B).left.act (same a x' x g) (atChart a y) (legs a x y f) =
      legs a x' y (fun t => (g t).thenTo (f t)) := by
  have e : lower (chart a A) (same a x' x g) = send g :=
    (full (chart a A) (atChart a x) (atChart a x')).apply_symm_apply _
  change (Bibundle.identity (ambient a)).left.act (lower (chart a A) (same a x' x g))
    (underlying a y) (express (send f)) =
      express (send (fun t => (g t).thenTo (f t)))
  rw [e,compose]
  exact post _ _
end Orbifolds.OrbitAtlas.Observed

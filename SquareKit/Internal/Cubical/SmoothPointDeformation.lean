import SquareKit.Internal.Cubical.SmoothChainExtension
import SquareKit.Internal.Cubical.SmoothPointPatch
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Products

/-! Two natural interval maps from the identity and the reassembled
descent datum to a common endpoint. Both fix all canonical data. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {B : Presheaf.Context.{u}}

abbrev Entries (B : Presheaf.Context.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) :=
  ((pointMode.directImage.obj B).obj X).obj I

/-- Evaluate the categorical product of cubical sets pointwise. -/
def coordinates (B : Presheaf.Context.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) :
    Entries B X I ≃ ((X ⟶ op point) → B.obj I) :=
  ((piObjIso (fun _ : X ⟶ op point => B) I) ≪≫
    Types.productIso.{0,u} (fun _ : X ⟶ op point => B.obj I)).toEquiv

theorem coord_apply (a : Entries B X I) (q : X ⟶ op point) :
    coordinates B X I a q = (Pi.π (fun _ : X ⟶ op point => B) q).app I a :=
  ConcreteCategory.congr_hom (piObjIso_hom_comp_π (fun _ : X ⟶ op point => B) I q) a

theorem coord_cube (a : Entries B X I) (k : I ⟶ J) (q : X ⟶ op point) :
    coordinates B X J (((pointMode.directImage.obj B).obj X).map k a) q =
      B.map k (coordinates B X I a q) := by
  rw [coord_apply, coord_apply]
  exact NatTrans.naturality_apply (Pi.π (fun _ : X ⟶ op point => B) q) k a

theorem coord_smooth (a : Entries B X I) (f : X ⟶ Y) (q : Y ⟶ op point) :
    coordinates B Y I (((pointMode.directImage.obj B).map f).app I a) q =
      coordinates B X I a (f ≫ q) := by
  rw [coord_apply, coord_apply]
  have h := Pi.lift_comp_π (fun r : Y ⟶ op point => Pi.π (fun _ : X ⟶ op point => B) (f ≫ r)) q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h I) a

namespace Descent
open Chain
variable {S : Sieve X.unop}

structure Corner (I : Cubeᵒᵖ) where
  s : Weight I
  t : Weight I
  full : s = Cube.endpoint _ true ∨ t = Cube.endpoint _ true

def Corner.subst (r : Corner I) (k : I ⟶ J) : Corner J where
  s := Cube.comp k.unop r.s
  t := Cube.comp k.unop r.t
  full := Or.imp (fun h => (congrArg (Cube.comp k.unop) h).trans (Cube.comp_endpoint _ _))
    (fun h => (congrArg (Cube.comp k.unop) h).trans (Cube.comp_endpoint _ _)) r.full

variable (d : Descent (pointMode.directImage.obj B) S I)

/-- Evaluate at each final point q by extending the weighted chain to q
and reading the new value at the identity of the point. -/
def deform (r : Corner I) : Descent (pointMode.directImage.obj B) S I where
  get {J} k {_ Z} f hf c hc := (coordinates B Z J).symm fun q =>
    coordinates B (op point) J
      (d.get k f hf (extend (r.subst k).s (r.subst k).t q c)
        (extend_valid (r.subst k).full q hc)) (𝟙 _)
  natural {J K} k l {_ Z} f hf c hc := by
    apply (coordinates B Z K).injective
    funext q
    rw [coord_cube, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← coord_cube,
      d.natural]
    have eq : (extend (r.subst k).s (r.subst k).t q c).subst l =
        extend (r.subst (k ≫ l)).s (r.subst (k ≫ l)).t q (c.subst l) := by
      rw [extend_subst]
      exact congrArg₂ (fun s t => extend s t q (c.subst l))
        (Category.assoc l.unop k.unop r.s).symm (Category.assoc l.unop k.unop r.t).symm
    simp only [eq]
  omit_zero {J} k {_ Z _ V} f hf {c e} hc he {g h} del := by
    apply (coordinates B Z J).injective
    funext q
    rw [coord_smooth, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h' := d.omit_zero k f hf (extend_valid (r.subst k).full q hc)
      (extend_valid (r.subst k).full (h ≫ q) he) (del.extend_right _ _ q)
    rw [h', coord_smooth, Category.id_comp]

def Corner.start (I : Cubeᵒᵖ) : Corner I :=
  ⟨Cube.endpoint _ true, Cube.endpoint _ false, Or.inl rfl⟩

def Corner.finish (I : Cubeᵒᵖ) : Corner I :=
  ⟨Cube.endpoint _ false, Cube.endpoint _ true, Or.inr rfl⟩

theorem deform_start : deform d (Corner.start I) = d := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply (coordinates B Z J).injective
  funext q
  simp only [deform, Corner.start, Corner.subst, Cube.comp_endpoint, Equiv.apply_symm_apply]
  have h := d.omit_zero k f hf
    (extend_valid (s := Cube.endpoint _ true) (t := Cube.endpoint _ false) (Or.inl rfl) q hc)
    hc (omit_extension q c)
  rw [h, coord_smooth]
  simp

theorem deform_cube (r : Corner I) (k : I ⟶ J) :
    (deform d r).cube k = deform (d.cube k) (r.subst k) := by
  apply Descent.ext
  funext K l Y Z f hf c hc
  have e : r.subst (k ≫ l) = (r.subst k).subst l := by
    cases r
    simp only [Corner.subst]
    congr 1
    · exact Category.assoc l.unop k.unop _
    · exact Category.assoc l.unop k.unop _
  simp only [deform, cube, e]

theorem deform_restrict (r : Corner I) (f : X ⟶ Y) :
    (restrict _ S f).app I (deform d r) =
      deform ((restrict _ S f).app I d) r := rfl

private theorem omit_first {Y Z W : Siteᵒᵖ} (k : I ⟶ J) (f : X ⟶ Y) (hf : S f.unop)
    (g : Y ⟶ Z) {c : Chain J Z W} (hc : c.Valid) :
    d.get k f hf (.step (Cube.endpoint _ false) g c) (Or.inr hc) =
      d.get k (f ≫ g) (S.downward_closed hf g.unop) c hc := by
  simpa using d.omit_zero k f hf (c := .step (Cube.endpoint _ false) g c) (Or.inr hc)
    hc (.first g c)

private theorem full_tail {Y Z : Siteᵒᵖ} (q : Z ⟶ op point) (c : Chain J Y Z) :
    (extend (Cube.endpoint _ false) (Cube.endpoint _ true) q c).Valid := by
  induction c with
  | last => exact Or.inr rfl
  | step r g c ih => exact Or.inr (ih q)

/-- When all old weights vanish, only the composite point survives.
The remaining suffix need not contain a unit weight before extension. -/
theorem collapse {Y Z : Siteᵒᵖ} (k : I ⟶ J) (f : X ⟶ Y) (hf : S f.unop)
    (q : Z ⟶ op point) (c : Chain J Y Z) :
    d.get k f hf (extend (Cube.endpoint _ false) (Cube.endpoint _ true) q c) (full_tail q c) =
    d.get k (f ≫ c.path ≫ q) (S.downward_closed hf (c.path ≫ q).unop)
      (.last (Cube.endpoint _ true)) rfl := by
  induction c with
  | last r =>
    simp only [extend, Cube.meet_zero, path, Category.id_comp]
    exact omit_first d k f hf q (c := .last (Cube.endpoint _ true)) rfl
  | step r g c ih =>
    simp only [extend, Cube.meet_zero, path, Category.assoc]
    have h := (omit_first d k f hf g (full_tail q c)).trans
      (ih (f ≫ g) (S.downward_closed hf g.unop) q)
    simpa only [Category.assoc] using h

theorem read_patch (hs : S ∈ SmoothOpenSite.topology X.unop) (p : X ⟶ op point) :
    coordinates B X I ((patch S hs B).app I d) p =
      coordinates B (op point) I
        (d.get (𝟙 I) p (mem_point S hs p) (.last (Cube.endpoint _ true)) rfl) (𝟙 _) := by
  rw [coord_apply, coord_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (patch_coord S hs B p) I) d

theorem deform_finish (hs : S ∈ SmoothOpenSite.topology X.unop) :
    deform d (Corner.finish I) = unit S ((patch S hs B).app I d) := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply (coordinates B Z J).injective
  funext q
  simp only [deform, Corner.finish, Corner.subst, Cube.comp_endpoint, Equiv.apply_symm_apply]
  rw [collapse]
  simp only [unit, coord_cube, coord_smooth, read_patch, Category.assoc]
  rw [← coord_cube]
  have h := d.natural (𝟙 I) k (f ≫ c.path ≫ q) (mem_point S hs _)
    (.last (Cube.endpoint _ true)) rfl
  simpa only [Chain.subst, Cube.comp_endpoint, Category.id_comp] using
    congrArg (fun x => coordinates B (op point) J x (𝟙 _)) h.symm

theorem deform_unit (a : Entries B X I) (r : Corner I) :
    deform (unit (A := pointMode.directImage.obj B) S a) r = unit S a := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply (coordinates B Z J).injective
  funext q
  simp only [deform, unit, Equiv.apply_symm_apply, coord_cube, coord_smooth,
    Category.comp_id, path_extend, Category.assoc]

theorem coord_post {L : Presheaf.Context.{u}} (α : B ⟶ L) (a : Entries B X I)
    (q : X ⟶ op point) :
    coordinates L X I (((pointMode.directImage.map α).app X).app I a) q =
      α.app I (coordinates B X I a q) := by
  rw [coord_apply, coord_apply]
  have h := Pi.lift_comp_π (fun p : X ⟶ op point => Pi.π (fun _ : X ⟶ op point => B) p ≫ α) q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h I) a

theorem deform_post {L : Presheaf.Context.{u}} (α : B ⟶ L) (r : Corner I) :
    map (pointMode.directImage.map α) (deform d r) =
      deform (map (pointMode.directImage.map α) d) r := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  apply (coordinates L Z J).injective
  funext q
  simp only [map, deform, coord_post, Equiv.apply_symm_apply]

theorem deform_over {L : Presheaf.Context.{u}} (α : B ⟶ L) (r : Corner I)
    (a : Entries L X I) (h : map (pointMode.directImage.map α) d = unit S a) :
    map (pointMode.directImage.map α) (deform d r) = unit S a := by
  rw [deform_post, h, deform_unit]

open Presheaf

def side (b : Bool) (w : Weight I) : Corner I :=
  if b then ⟨w, Cube.endpoint _ true, Or.inr rfl⟩
  else ⟨Cube.endpoint _ true, w, Or.inl rfl⟩

theorem side_subst (b : Bool) (w : Weight I) (k : I ⟶ J) :
    (side b w).subst k = side b (Cube.comp k.unop w) := by
  cases b <;> simp [side, Corner.subst]

variable (S : Sieve X.unop) (B : Context.{u})

abbrev pointData := dataAt (pointMode.directImage.obj B) S

/-- False starts at identity, true at patch followed by the unit.
Both finish at the extended chain with all original weights retained. -/
def leg (b : Bool) : total (interval (pointData S B)) ⟶ pointData S B where
  app I := TypeCat.ofHom fun z => deform z.1 (side b z.2.down)
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ((deform_cube z.1 (side b z.2.down) k).trans
      (congrArg (deform (cube z.1 k)) (side_subst b z.2.down k))).symm

theorem leg_start :
    endpointSub (pointData S B) false ≫ leg S B false = 𝟙 _ := by
  ext I x
  exact deform_start x

theorem leg_finish (hs : S ∈ SmoothOpenSite.topology X.unop) :
    endpointSub (pointData S B) false ≫ leg S B true =
      patch S hs B ≫ eta _ S := by
  ext I x
  exact deform_finish x hs

theorem leg_joint :
    endpointSub (pointData S B) true ≫ leg S B false =
      endpointSub (pointData S B) true ≫ leg S B true := rfl

theorem leg_fixed (b : Bool) :
    liftSub (interval (pointData S B)) (eta _ S) ≫ leg S B b =
      projection (interval _) ≫ eta _ S := by
  ext I x
  exact deform_unit x.1 (side b x.2.down)

theorem leg_restrict (b : Bool) (f : X ⟶ Y) :
    leg S B b ≫ restrict _ S f =
      liftSub (interval (pointData (X := Y) (S.pullback f.unop) B))
        (restrict (pointMode.directImage.obj B) S f) ≫
      leg (X := Y) (S.pullback f.unop) B b := rfl

theorem leg_post (b : Bool) {L : Context.{u}} (α : B ⟶ L) :
    leg S B b ≫ post S (pointMode.directImage.map α) =
      liftSub (interval (pointData S L)) (post S (pointMode.directImage.map α)) ≫ leg S L b := by
  ext I x
  exact deform_post x.1 α (side b x.2.down)

theorem leg_over (b : Bool) {L Δ : Context.{u}} (α : B ⟶ L)
    (a : Δ ⟶ (pointMode.directImage.obj L).obj X) (v : Δ ⟶ pointData S B)
    (h : v ≫ post S (pointMode.directImage.map α) =
      a ≫ eta (pointMode.directImage.obj L) S) :
    liftSub (interval (pointData S B)) v ≫ leg S B b ≫ post S (pointMode.directImage.map α) =
      projection (interval Δ) ≫ a ≫ eta (pointMode.directImage.obj L) S := by
  ext I x
  exact deform_over (v.app I x.1) α (side b x.2.down) (a.app I x.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h I) x.1)

end Descent
end SquareKit.Cubical.SmoothModes

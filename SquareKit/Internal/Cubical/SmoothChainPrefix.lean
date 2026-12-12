import SquareKit.Internal.Cubical.SmoothPointDeformation

/-! Inserting a first vertex in each chain contracts the restricted
descent datum to that supplied by a single covered arrow. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u
variable {X Y Z U V : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
namespace Chain

def scale (s : Weight I) : {X Y : Siteᵒᵖ} → Chain I X Y → Chain I X Y
  | _, _, .last r => .last (Cube.meet r s)
  | _, _, .step r f c => .step (Cube.meet r s) f (scale s c)

theorem scale_one (c : Chain I X Y) : scale (Cube.endpoint _ true) c = c := by
  induction c <;> simp_all only [scale, Cube.meet_one]

theorem path_scale (s : Weight I) (c : Chain I X Y) : (scale s c).path = c.path := by
  induction c <;> simp_all only [scale, path]

theorem scale_subst (s : Weight I) (c : Chain I X Y) (k : I ⟶ J) :
    (scale s c).subst k = scale (Cube.comp k.unop s) (c.subst k) := by
  induction c <;> simp_all only [scale, subst, Cube.comp_meet]

theorem Omit.scale_both {c : Chain I X Y} {d : Chain I U V}
    {g : X ⟶ U} {h : V ⟶ Y} (e : Omit c d g h) (s : Weight I) :
    Omit (scale s c) (scale s d) g h := by
  induction e with
  | first => simp only [scale, Cube.zero_meet]; exact .first _ _
  | final => simp only [scale, Cube.zero_meet]; exact .final _ _
  | later _ _ _ ih => exact .later _ _ ih

end Chain

namespace Descent
open Chain
variable {A : Ordinary.{u}} {S : Sieve X.unop}

theorem Corner.prepend_valid (r : Corner I) (g : Y ⟶ Z) {c : Chain I Z U} (hc : c.Valid) :
    (Chain.step r.t g (scale r.s c)).Valid := by
  rcases r.full with h | h
  · rw [h, scale_one]
    exact Or.inr hc
  · exact Or.inl h

variable (d : Descent A S I) (f : X ⟶ Y) (hf : S f.unop)

theorem Corner.subst_comp (r : Corner I) (k : I ⟶ J) (l : J ⟶ K) :
    r.subst (k ≫ l) = (r.subst k).subst l := by
  cases r
  simp only [Corner.subst]
  congr 1 <;> exact Category.assoc l.unop k.unop _

def prepend (d : Descent A S I) (f : X ⟶ Y) (hf : S f.unop) (r : Corner I) :
    Descent A (S.pullback f.unop) I where
  get {_} k {_ _} g _ c hc :=
    d.get k f hf _ ((r.subst k).prepend_valid g hc)
  natural {_ _} k l {_ _} g _ c hc := by
    rw [d.natural]
    simp only [Chain.subst, scale_subst, Corner.subst_comp]
    rfl
  omit_zero {_} k {_ _ _ _} g _ {_ _} hc he {_ _} del := by
    have h := d.omit_zero k f hf ((r.subst k).prepend_valid g hc)
      ((r.subst k).prepend_valid _ he) (.later _ _ (del.scale_both _))
    simpa only [Category.comp_id] using h

theorem prepend_start (hf : S f.unop) :
    prepend d f hf (Corner.start I) = (restrict A S f).app I d := by
  apply Descent.ext
  funext J k Z U g hg c hc
  change _ = d.get k (f ≫ g) hg c hc
  simp only [prepend, Corner.start, Corner.subst, Cube.comp_endpoint, scale_one]
  simpa using d.omit_zero k f hf (c := .step (Cube.endpoint _ false) g c) (Or.inr hc)
    hc (.first g c)

theorem prepend_cube (hf : S f.unop) (r : Corner I) (k : I ⟶ J) :
    (prepend d f hf r).cube k = prepend (d.cube k) f hf (r.subst k) := by
  apply Descent.ext
  funext K l Z U g hg c hc
  simp only [prepend, cube, Corner.subst_comp]

theorem collapse_tail (hf : S f.unop) (k : I ⟶ J) (g : Y ⟶ Z) (c : Chain J Z U) :
    d.get k f hf (.step (Cube.endpoint _ true) g (scale (Cube.endpoint _ false) c)) (Or.inl rfl) =
      (A.map (g ≫ c.path)).app J (d.get k f hf (.last (Cube.endpoint _ true)) rfl) := by
  induction c with
  | last r =>
    simp only [scale, Cube.meet_zero, path, Category.comp_id]
    simpa using d.omit_zero k f hf
      (c := .step (Cube.endpoint _ true) g (.last (Cube.endpoint _ false))) (Or.inl rfl)
      (d := .last (Cube.endpoint _ true)) (by rfl) (.final (Cube.endpoint _ true) g)
  | step r h c ih =>
    simp only [scale, Cube.meet_zero, path]
    have e := d.omit_zero k f hf
      (c := .step (Cube.endpoint _ true) g
        (.step (Cube.endpoint _ false) h (scale (Cube.endpoint _ false) c)))
      (d := .step (Cube.endpoint _ true) (g ≫ h) (scale (Cube.endpoint _ false) c))
      (Or.inl rfl) (Or.inl rfl)
      (.later (Cube.endpoint _ true) g (.first h (scale (Cube.endpoint _ false) c)))
    simp only [Category.comp_id, A.map_id, NatTrans.id_app, types_id_apply] at e
    rw [e, ih (g ≫ h), Category.assoc]

theorem prepend_finish (hf : S f.unop) :
    prepend d f hf (Corner.finish I) = unit _ ((sample A S f hf).app I d) := by
  apply Descent.ext
  funext J k Z U g hg c hc
  simp only [prepend, Corner.finish, Corner.subst, Cube.comp_endpoint, collapse_tail, unit]
  rw [← NatTrans.naturality_apply]
  have e := d.natural (𝟙 I) k f hf (.last (Cube.endpoint _ true)) rfl
  simp only [Chain.subst, Category.id_comp, Cube.comp_endpoint] at e
  exact congrArg ((A.map (g ≫ c.path)).app J) e.symm

theorem prepend_unit (hf : S f.unop) (a : (A.obj X).obj I) (r : Corner I) :
    prepend (unit S a) f hf r = unit _ ((A.map f).app I a) := by
  apply Descent.ext
  funext J k Z U g hg c hc
  simp only [prepend, unit, path, path_scale, A.map_comp, NatTrans.comp_app, types_comp_apply]

theorem prepend_map {B : Ordinary.{u}} (α : A ⟶ B) (hf : S f.unop) (r : Corner I) :
    map α (prepend d f hf r) = prepend (map α d) f hf r := rfl

theorem prepend_over {B : Ordinary.{u}} (α : A ⟶ B) (hf : S f.unop) (r : Corner I)
    (b : (B.obj X).obj I) (h : map α d = unit S b) :
    map α (prepend d f hf r) = unit _ ((B.map f).app I b) := by
  rw [prepend_map, h, prepend_unit]

end Descent
end SquareKit.Cubical.SmoothModes

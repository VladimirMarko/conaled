import SquareKit.Internal.Cubical.SmoothChainPrefix
import SquareKit.Internal.Cubical.SmoothDescentFilling

/-! Join two weighted chains across a smooth arrow. At opposite ends of the corner,
the inner descent datum is restriction or the unit on one outer observation. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.Chain
open CategoryTheory Opposite SmoothPresentationSite
variable {I J : Cubeᵒᵖ} {X Y Z W U V : Siteᵒᵖ}

def append : {X Y : Siteᵒᵖ} → Chain I X Y → (Y ⟶ Z) → Chain I Z W → Chain I X W
  | _, _, .last r, f, d => .step r f d
  | _, _, .step r g c, f, d => .step r g (append c f d)

theorem path_append (c : Chain I X Y) (f : Y ⟶ Z) (d : Chain I Z W) :
    (c.append f d).path = c.path ≫ f ≫ d.path := by
  induction c with
  | last => simp [append, path]
  | step r g c ih => simp [append, path, ih]

theorem valid_append (c : Chain I X Y) (f : Y ⟶ Z) (d : Chain I Z W) :
    (c.append f d).Valid ↔ c.Valid ∨ d.Valid := by
  induction c <;> simp_all only [append, Valid, or_assoc]

theorem subst_append (c : Chain I X Y) (f : Y ⟶ Z) (d : Chain I Z W) (k : I ⟶ J) :
    (c.append f d).subst k = (c.subst k).append f (d.subst k) := by
  induction c <;> simp_all only [append, subst]

theorem Omit.append_left {c : Chain I X Y} {c' : Chain I U V}
    {g : X ⟶ U} {h : V ⟶ Y} (e : Omit c c' g h) (f : Y ⟶ Z) (d : Chain I Z W) :
    Omit (c.append f d) (c'.append (h ≫ f) d) g (𝟙 _) := by
  induction e with
  | first => simp only [Category.id_comp]; exact .first _ _
  | final => exact .later _ _ (.first _ _)
  | later r l e ih => exact .later r l (ih f)

theorem Omit.append_right {d : Chain I Z W} {d' : Chain I U V}
    {g : Z ⟶ U} {h : V ⟶ W} (e : Omit d d' g h) (c : Chain I X Y) (f : Y ⟶ Z) :
    Omit (c.append f d) (c.append (f ≫ g) d') (𝟙 _) h := by
  induction c with
  | last => exact .later _ _ e
  | step r l c ih =>
    simpa only [append, Category.comp_id] using Omit.later r l (ih f)

end SquareKit.Cubical.SmoothModes.Chain
namespace SquareKit.Cubical.SmoothModes.Descent
open CategoryTheory Opposite SmoothPresentationSite Chain
universe u
variable {I J K : Cubeᵒᵖ} {X Y Z W U V : Siteᵒᵖ} {A : Ordinary.{u}} {S : Sieve X.unop}

theorem Corner.join_valid (r : Corner I) {c : Chain I X Y} (hc : c.Valid) (f : Y ⟶ Z)
    {b : Chain I Z W} (hb : b.Valid) :
    ((scale r.t c).append f (scale r.s b)).Valid := by
  rw [valid_append]
  rcases r.full with h | h
  · exact Or.inr (by rwa [h, scale_one])
  · exact Or.inl (by rwa [h, scale_one])

def splice (d : Descent A S I) (f : X ⟶ Y) (hf : S f.unop) (c : Chain I Y Z)
    (hc : c.Valid) (T : Sieve Z.unop) (r : Corner I) : Descent A T I where
  get {_} k {_ _} g _ b hb := d.get k f hf _ ((r.subst k).join_valid (valid_subst k hc) g hb)
  natural {_ _} k l {_ _} g _ b hb := by
    rw [d.natural]
    simp only [subst_append, scale_subst, Corner.subst_comp, Chain.subst_comp]
    rfl
  omit_zero {_} k {_ _ _ _} g _ {_ _} hc' he {_ _} del := by
    have h := d.omit_zero k f hf ((r.subst k).join_valid (valid_subst k hc) g hc')
      ((r.subst k).join_valid (valid_subst k hc) _ he) ((del.scale_both _).append_right _ _)
    simpa only [Category.comp_id] using h

variable (d : Descent A S I) (f : X ⟶ Y) (hf : S f.unop)

theorem collapse_left (hf : S f.unop) (k : I ⟶ J) (c : Chain J Y Z)
    (g : Z ⟶ U) {b : Chain J U V} (hb : b.Valid) :
    d.get k f hf ((scale (Cube.endpoint _ false) c).append g b) ((valid_append _ _ _).mpr (.inr hb)) =
      d.get k (f ≫ c.path ≫ g) (S.downward_closed hf (c.path ≫ g).unop) b hb := by
  induction c generalizing X with
  | last r =>
    simp only [scale, Cube.meet_zero, append, path, Category.id_comp]
    simpa using d.omit_zero k f hf (c := .step (Cube.endpoint _ false) g b) (Or.inr hb) hb (.first g b)
  | step r l c ih =>
    simp only [scale, Cube.meet_zero, append, path]
    let t := (scale (Cube.endpoint _ false) c).append g b
    have ht : t.Valid := (valid_append _ _ _).mpr (.inr hb)
    have h := d.omit_zero k f hf (c := .step (Cube.endpoint _ false) l t) (Or.inr ht) ht (.first l t)
    simpa only [Category.assoc, Functor.map_id, NatTrans.id_app, id_apply] using
      h.trans (by simpa using ih d (f ≫ l) (S.downward_closed hf l.unop) g)

theorem omit_final (c : Chain I Y Z) (g : Z ⟶ U) :
    Omit (c.append g (.last (Cube.endpoint _ false))) c (𝟙 _) g := by
  induction c with
  | last => exact .final _ _
  | step r l c ih => simpa only [append, Category.comp_id] using Omit.later r l (ih g)

theorem collapse_right (hf : S f.unop) (k : I ⟶ J) {c : Chain J Y Z} (hc : c.Valid)
    (g : Z ⟶ U) (b : Chain J U V) :
    d.get k f hf (c.append g (scale (Cube.endpoint _ false) b)) ((valid_append _ _ _).mpr (.inl hc)) =
      (A.map (g ≫ b.path)).app J (d.get k f hf c hc) := by
  induction b with
  | last r =>
    simp only [scale, Cube.meet_zero, path, Category.comp_id]
    simpa using d.omit_zero k f hf ((valid_append _ _ _).mpr (.inl hc)) hc (omit_final c g)
  | step r l b ih =>
    simp only [scale, Cube.meet_zero, path]
    have h := d.omit_zero k f hf ((valid_append _ _ _).mpr (.inl hc))
      ((valid_append _ _ _).mpr (.inl hc))
      ((Omit.first l (scale (Cube.endpoint _ false) b)).append_right c g)
    simp only [Category.comp_id, A.map_id, NatTrans.id_app, types_id_apply] at h
    rw [h, ih, Category.assoc]

theorem splice_start (hf : S f.unop) {c : Chain I Y Z} (hc : c.Valid) :
    splice d f hf c hc (S.pullback (f ≫ c.path).unop) (Corner.start I) =
      (restrict A S (f ≫ c.path)).app I d := by
  apply Descent.ext
  funext J k U V g hg b hb
  change _ = d.get k ((f ≫ c.path) ≫ g) hg b hb
  simp only [splice, Corner.start, Corner.subst, Cube.comp_endpoint, scale_one, Category.assoc]
  simpa only [path_subst] using collapse_left d f hf k (c.subst k) g hb

theorem splice_finish (hf : S f.unop) {c : Chain I Y Z} (hc : c.Valid) (T : Sieve Z.unop) :
    splice d f hf c hc T (Corner.finish I) = unit _ (d.get (𝟙 I) f hf c hc) := by
  apply Descent.ext
  funext J k U V g hg b hb
  simp only [splice, Corner.finish, Corner.subst, Cube.comp_endpoint, scale_one, unit]
  rw [← NatTrans.naturality_apply]
  have e := d.natural (𝟙 I) k f hf c hc
  rw [Category.id_comp] at e
  exact (collapse_right d f hf k (valid_subst k hc) g b).trans
    (congrArg ((A.map (g ≫ b.path)).app J) e.symm)

theorem splice_unit (hf : S f.unop) {c : Chain I Y Z} (hc : c.Valid) (T : Sieve Z.unop)
    (a : (A.obj X).obj I) (r : Corner I) :
    splice (unit S a) f hf c hc T r = unit T ((A.map (f ≫ c.path)).app I a) := by
  apply Descent.ext
  funext J k U V g hg b hb
  simp only [splice, unit, path_append, path_scale, path_subst, A.map_comp, NatTrans.comp_app,
    types_comp_apply]

theorem splice_cube (hf : S f.unop) {c : Chain I Y Z} (hc : c.Valid) (T : Sieve Z.unop)
    (r : Corner I) (k : I ⟶ J) :
    (splice d f hf c hc T r).cube k =
      splice (d.cube k) f hf (c.subst k) (valid_subst k hc) T (r.subst k) := by
  apply Descent.ext
  funext K l U V g hg b hb
  simp only [splice, cube, Corner.subst_comp, Chain.subst_comp]

theorem splice_omit (hf : S f.unop) {c : Chain I Y Z} {b : Chain I U V}
    (hc : c.Valid) (hb : b.Valid) {l : Y ⟶ U} {h : V ⟶ Z} (e : Omit c b l h)
    (T : Sieve V.unop) (r : Corner I) :
    splice d f hf c hc (T.pullback h.unop) r =
      (restrict A T h).app I (splice d (f ≫ l) (S.downward_closed hf l.unop) b hb T r) := by
  apply Descent.ext
  funext J k R Q g hg a ha
  have t := d.omit_zero k f hf ((r.subst k).join_valid (valid_subst k hc) g ha)
    ((r.subst k).join_valid (valid_subst k hb) (h ≫ g) ha)
    (((e.subst k).scale_both _).append_left g _)
  simp only [A.map_id, NatTrans.id_app, types_id_apply] at t
  exact t

theorem splice_post {B : Ordinary.{u}} (α : A ⟶ B) (hf : S f.unop)
    {c : Chain I Y Z} (hc : c.Valid) (T : Sieve Z.unop) (r : Corner I) :
    map α (splice d f hf c hc T r) = splice (map α d) f hf c hc T r := rfl

end SquareKit.Cubical.SmoothModes.Descent

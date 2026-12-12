import SquareKit.Internal.Cubical.SmoothPatchInput
import SquareKit.Internal.Cubical.SmoothChainSplice

/-! Apply a patch to each inner datum. The resulting outer datum is stationary
on canonical inputs, and becomes canonical on the patched value at one end. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Descent Chain
universe u
variable {X Y Z U V W : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {M B : Ordinary.{u}} {p : M ⟶ B}

def inner (x : PatchInput p X I) (k : I ⟶ J) (f : X ⟶ Y) (hf : x.sieve f.unop)
    (c : Chain J Y Z) (hc : c.Valid) (r : Corner J) : PatchInput p Z J where
  sieve := x.sieve.pullback (f ≫ c.path).unop
  covers := SmoothOpenSite.topology.pullback_stable _ x.covers
  base := move x.base (f ≫ c.path) k
  data := splice (x.data.cube k) f hf c hc _ r
  over := by
    intro K l U V g hg b hb
    refine (x.over (k ≫ l) f hf _ ((r.subst l).join_valid (valid_subst l hc) g hb)).trans ?_
    rw [path_append, path_scale, path_scale, path_subst, move_move, Category.assoc]

variable (x : PatchInput p X I) (k : I ⟶ J) (f : X ⟶ Y)
    (hf : x.sieve f.unop) (c : Chain J Y Z) (hc : c.Valid) (r : Corner J)

theorem inner_cube (hf : x.sieve f.unop) (hc : c.Valid) (l : J ⟶ K) :
    (inner x k f hf c hc r).act (𝟙 Z) l =
      inner x (k ≫ l) f hf (c.subst l) (valid_subst l hc) (r.subst l) := by
  refine ext (by simp [inner, act, path_subst]) (by simp [inner, act, move_move, path_subst]) ?_
  intro L m R Q g hg hg' a ha
  change (inner x k f hf c hc r).data.get (l ≫ m) (𝟙 Z ≫ g) hg a ha = _
  simp only [inner, cube, splice, Category.id_comp, Category.assoc,
    Corner.subst_comp, Chain.subst_comp]

theorem inner_omit (hf : x.sieve f.unop) (hc : c.Valid) {b : Chain J U V} (hb : b.Valid)
    {g : Y ⟶ U} {h : V ⟶ Z} (e : Omit c b g h) :
    inner x k f hf c hc r =
      (inner x k (f ≫ g) (x.sieve.downward_closed hf g.unop) b hb r).act h (𝟙 J) := by
  refine ext (by simp [inner, act, e.path_eq, Sieve.pullback_comp, Category.assoc])
    (by simp [inner, act, e.path_eq, move_move]) ?_
  intro L m R Q l hl hl' a ha
  have t := x.data.omit_zero (k ≫ m) f hf ((r.subst m).join_valid (valid_subst m hc) l ha)
    ((r.subst m).join_valid (valid_subst m hb) (h ≫ l) ha)
    (((e.subst m).scale_both _).append_left l _)
  simp only [M.map_id, NatTrans.id_app, types_id_apply] at t
  simp only [inner, act, cube, Category.id_comp]
  exact t

theorem inner_act (l : X ⟶ U) (j : I ⟶ K) (m : K ⟶ J) (g : U ⟶ Y)
    (hg : (x.act l j).sieve g.unop) (hc : c.Valid) :
    inner (x.act l j) m g hg c hc r =
      inner x (j ≫ m) (l ≫ g) hg c hc r := by
  refine ext (by simp [inner, act, Sieve.pullback_comp, Category.assoc])
    (by simp [inner, act, move_move]) ?_
  intro R n P Q a ha ha' b hb
  change x.data.get (j ≫ m ≫ n) (l ≫ g) hg _ _ = _
  simp only [inner, splice, cube, Category.assoc]

variable (R : Patching (Projection.ofMap p))

def patchSplice (x : PatchInput p X I) (r : Corner I) : PatchInput p X I where
  sieve := x.sieve
  covers := x.covers
  base := x.base
  data := {
    get {_} k {_ _} f hf c hc := atLabel (apply R) (inner x k f hf c hc (r.subst k))
    natural {J K} k l {_ Z} f hf c hc := by
      rw [Corner.subst_comp, ← inner_cube]
      let y := inner x k f hf c hc (r.subst k)
      have h := (label_move (apply R) y (𝟙 Z) l).symm.trans
        (congrArg (atLabel (apply R)) (move_eq y (𝟙 Z) l))
      simpa only [move, M.map_id, NatTrans.id_app, types_id_apply] using h
    omit_zero {J} k {_ Z _ V} f hf {c b} hc hb {g h} e := by
      rw [inner_omit _ _ _ _ _ hf hc hb e]
      let y := inner x k (f ≫ g) (x.sieve.downward_closed hf g.unop) b hb (r.subst k)
      have t := (label_move (apply R) y h (𝟙 J)).symm.trans
        (congrArg (atLabel (apply R)) (move_eq y h (𝟙 J)))
      simpa only [move, (M.obj Z).map_id, types_id_apply] using t.symm }
  over := by
    intro J k Y Z f hf c hc
    exact R.patch_over _ _ _ _

theorem patchSplice_act (r : Corner I) (f : X ⟶ Y) (k : I ⟶ J) :
    (patchSplice R x r).act f k = patchSplice R (x.act f k) (r.subst k) := by
  refine ext rfl rfl ?_
  intro K l U V g hg hg' b hb
  change atLabel (apply R) (inner x (k ≫ l) (f ≫ g) hg b hb (r.subst (k ≫ l))) =
    atLabel (apply R) (inner (x.act f k) l g hg' b hb ((r.subst k).subst l))
  rw [Corner.subst_comp]
  exact congrArg (atLabel (apply R)) (inner_act x b _ f k l g hg' hb).symm

theorem inner_start (hf : x.sieve f.unop) (hc : c.Valid) :
    inner x k f hf c hc (.start J) = x.act (f ≫ c.path) k := by
  refine ext rfl rfl ?_
  intro L m U V g hg hg' b hb
  simp only [inner, splice_start]
  rfl

def patched (x : PatchInput p X I) : Covered M X I :=
  ⟨x.sieve, x.covers, atLabel (apply R) x⟩

theorem patchSplice_start : patchSplice R x (.start I) = Covered.unit p (patched R x) := by
  refine ext rfl (R.patch_over _ _ _ _).symm ?_
  intro J k Y Z f hf hg c hc
  have e : (Corner.start I).subst k = Corner.start J := by
    simp only [Corner.start, Corner.subst, Cube.comp_endpoint]
  change atLabel (apply R) (inner x k f hf c hc ((Corner.start I).subst k)) =
    move (atLabel (apply R) x) (f ≫ c.path) k
  rw [e]
  refine Eq.trans ?_ (label_move (apply R) x (f ≫ c.path) k)
  exact congrArg (atLabel (apply R)) ((inner_start x k f c hf hc).trans (move_eq x _ _).symm)

def entry (x : PatchInput p X I) (k : I ⟶ J) (f : X ⟶ Y) (hf : x.sieve f.unop)
    (c : Chain J Y Z) (hc : c.Valid) : Covered M Z J :=
  ⟨_, SmoothOpenSite.topology.pullback_stable (f ≫ c.path).unop x.covers, x.data.get k f hf c hc⟩

theorem inner_finish (hf : x.sieve f.unop) (hc : c.Valid) :
    inner x k f hf c hc (.finish J) = Covered.unit p (entry x k f hf c hc) := by
  refine ext rfl (x.over k f hf c hc).symm ?_
  intro L m U V g hg hg' b hb
  simp only [inner, splice_finish]
  simp only [cube, Category.comp_id]
  rfl

theorem inner_unit (a : Covered M X I) (hf : a.sieve f.unop) (hc : c.Valid) :
    inner (Covered.unit p a) k f hf c hc r =
      Covered.unit p (a.act (f ≫ c.path) k) := by
  refine ext rfl (label_move p a.val _ _).symm ?_
  intro L l U V g hg hg' b hb
  have e : (Descent.unit a.sieve a.val).cube k =
      Descent.unit a.sieve ((M.obj X).map k a.val) :=
    (eta M a.sieve).naturality_apply k a.val |>.symm
  simp only [inner, Covered.unit, e, splice_unit]
  rw [NatTrans.naturality_apply]
  rfl

theorem patchSplice_unit (a : Covered M X I) (r : Corner I) :
    patchSplice R (Covered.unit p a) r = Covered.unit p (patched R (Covered.unit p a)) := by
  rw [← patchSplice_start]
  refine ext rfl rfl ?_
  intro J k Y Z f hf hg c hc
  exact congrArg (atLabel (apply R)) ((inner_unit (p := p) k f c (r.subst k) a hf hc).trans
    (inner_unit k f c ((Corner.start I).subst k) a hg hc).symm)

end SquareKit.Cubical.SmoothModes.PatchInput

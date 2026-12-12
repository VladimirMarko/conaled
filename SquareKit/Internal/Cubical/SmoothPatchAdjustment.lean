import SquareKit.Internal.Cubical.SmoothPatchSplice
import SquareKit.Internal.Cubical.SmoothPointContraction
import SquareKit.Internal.Cubical.SmoothPathLift

/-! Compare patching the unit with the identity on descent data, using
two legs that are stationary on canonical inputs. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Descent Chain
universe u
variable {X Y Z U V : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {M B : Ordinary.{u}} {p : M ⟶ B} (R : Patching (Projection.ofMap p))

def mapInverse (x : PatchInput p X I) (s : Weight I) : PatchInput p X I where
  sieve := x.sieve
  covers := x.covers
  base := x.base
  data := {
    get {J} k {_ _} f hf c hc :=
      R.inverse _ (entry x k f hf c hc).covers (x.data.get k f hf c hc) (Cube.comp k.unop s)
    natural {J K} k l {_ Z} f hf c hc := by
      have e := R.inverse_move _ (entry x k f hf c hc).covers
        (x.data.get k f hf c hc) (Cube.comp k.unop s) (𝟙 Z) l
      have a : Cube.comp l.unop (Cube.comp k.unop s) = Cube.comp (k ≫ l).unop s :=
        (Category.assoc l.unop k.unop s).symm
      rw [a] at e
      simpa [entry, move, path_subst, x.data.natural] using e
    omit_zero {J} k {_ Z _ V} f hf {c b} hc hb {g h} e := by
      have t := R.inverse_move _ (entry x k (f ≫ g) (x.sieve.downward_closed hf g.unop) b hb).covers
        (x.data.get k (f ≫ g) (x.sieve.downward_closed hf g.unop) b hb) (Cube.comp k.unop s) h (𝟙 J)
      have a : Cube.comp (𝟙 J).unop (Cube.comp k.unop s) = Cube.comp k.unop s :=
        Category.id_comp (X := J.unop) (Y := (⟨1⟩ : Cube)) (Cube.comp k.unop s)
      rw [a] at t
      simpa [entry, move, e.path_eq, Sieve.pullback_comp, x.data.omit_zero k f hf hc hb e] using t.symm }
  over := by
    intro J k Y Z f hf c hc
    exact (R.inverse_over _ _ _ _).trans (x.over k f hf c hc)

theorem mapInverse_act (x : PatchInput p X I) (s : Weight I) (f : X ⟶ Y) (k : I ⟶ J) :
    (mapInverse R x s).act f k = mapInverse R (x.act f k) (Cube.comp k.unop s) := by
  refine ext rfl rfl ?_
  intro K l U V g hg hg' b hb
  change R.inverse _ (entry x (k ≫ l) (f ≫ g) hg b hb).covers
    (x.data.get (k ≫ l) (f ≫ g) hg b hb) (Cube.comp (k ≫ l).unop s) =
    R.inverse _ (entry (x.act f k) l g hg' b hb).covers
      (x.data.get (k ≫ l) (f ≫ g) hg b hb) (Cube.comp l.unop (Cube.comp k.unop s))
  have a : Cube.comp l.unop (Cube.comp k.unop s) = Cube.comp (k ≫ l).unop s :=
    (Category.assoc l.unop k.unop s).symm
  rw [a]
  simp [entry, act, Sieve.pullback_comp]

theorem mapInverse_zero (x : PatchInput p X I) :
    mapInverse R x (Cube.endpoint _ false) = patchSplice R x (.finish I) := by
  refine ext rfl rfl ?_
  intro J k Y Z f hf hg c hc
  have e : (Corner.finish I).subst k = Corner.finish J := by
    simp only [Corner.finish, Corner.subst, Cube.comp_endpoint]
  change R.inverse _ (entry x k f hf c hc).covers (x.data.get k f hf c hc)
    (Cube.comp k.unop (Cube.endpoint _ false)) =
    atLabel (apply R) (inner x k f hg c hc ((Corner.finish I).subst k))
  rw [e, Cube.comp_endpoint]
  exact (R.zero _ _ _).trans (congrArg (atLabel (apply R)) (inner_finish x k f c hf hc).symm)

theorem mapInverse_one (x : PatchInput p X I) : mapInverse R x (Cube.endpoint _ true) = x := by
  refine ext rfl rfl ?_
  intro J k Y Z f hf hg c hc
  simp only [mapInverse, Cube.comp_endpoint, R.one]

theorem mapInverse_unit (a : Covered M X I) (s : Weight I) :
    mapInverse R (Covered.unit p a) s =
      Covered.unit p ⟨a.sieve, a.covers, R.inverse _ a.covers a.val s⟩ := by
  refine ext rfl (R.inverse_over _ _ _ _).symm ?_
  intro J k Y Z f hf hg c hc
  exact (R.inverse_move _ a.covers a.val s (f ≫ c.path) k).symm

def inverse (R : Patching (Projection.ofMap p)) : Line (all p) (all p) where
  val x s := mapInverse R x s
  natural x s f k := (move_eq _ _ _).trans ((mapInverse_act R x s f k).trans
    (congrArg (fun y => mapInverse R y _) (move_eq x f k).symm))

def segment (b : Bool) : Line (all p) (all p) where
  val x s := patchSplice R x (leg b s)
  natural x s f k := by
    refine (move_eq _ _ _).trans ((patchSplice_act _ _ _ _ _).trans ?_)
    rw [leg_subst]
    exact congrArg (fun y => patchSplice R y _) (move_eq x f k).symm

theorem segment_fixed (b : Bool) :
    (segment R b).reindex (Covered.unitMap p) =
      Line.const (((inverse R).reindex (Covered.unitMap p)).atEnd false) := by
  apply Line.ext
  intro X I a s
  exact (patchSplice_unit R a (leg b s)).trans
    ((patchSplice_unit R a (.finish I)).symm.trans (mapInverse_zero R _).symm)

def adjustment : PathAdjustment (Covered.unitMap p) (inverse R) where
  first := segment R false
  second := segment R true
  begin_at := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact (mapInverse_zero R x).symm
  middle := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have e : leg true (Cube.endpoint I.unop false) = leg false (Cube.endpoint I.unop true) := by
      simp only [leg, Chain.reverse, Cube.endpoint_reversal, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact congrArg (patchSplice R x) e
  fixed_first := segment_fixed R false
  fixed_second := segment_fixed R true

theorem inverse_one : (inverse R).atEnd true = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact mapInverse_one R x

theorem adjustment_end (x : PatchInput p X I) :
    atLabel ((adjustment R).second.atEnd true) x = Covered.unit p (patched R x) := by
  have e : leg true (Cube.endpoint I.unop true) = Corner.start I := by
    simp only [leg, Corner.start, Chain.reverse, Cube.endpoint_reversal, ↓reduceIte]
    rfl
  exact (congrArg (patchSplice R x) e).trans (patchSplice_start x R)

variable {P Q : Ordinary.{u}} {a : P ⟶ all p} {i : Q ⟶ P}

def alongUnit (R : Patching (Projection.ofMap p)) (g : Q ⟶ Covered.all M)
    (e : i ≫ a = g ≫ Covered.unitMap p) :
    PathAdjustment i ((inverse R).reindex a) where
  first := (adjustment R).first.reindex a
  second := (adjustment R).second.reindex a
  begin_at := congrArg (a ≫ ·) (adjustment R).begin_at
  middle := congrArg (a ≫ ·) (adjustment R).middle
  fixed_first := by
    change (segment R false).reindex (i ≫ a) =
      Line.const (((inverse R).reindex (i ≫ a)).atEnd false)
    rw [e]
    exact congrArg (fun L => Line.reindex L g) (segment_fixed R false)
  fixed_second := by
    change (segment R true).reindex (i ≫ a) =
      Line.const (((inverse R).reindex (i ≫ a)).atEnd false)
    rw [e]
    exact congrArg (fun L => Line.reindex L g) (segment_fixed R true)

theorem lift_along_unit (g : Q ⟶ Covered.all M) (e : i ≫ a = g ≫ Covered.unitMap p)
    {E : Ordinary.{u}} {q : E ⟶ all p} {F : Composition q} (hF : F.Lawful)
    (d : P ⟶ E) (hd : d ≫ q = a) :
    ∃ (b : P ⟶ E) (K : Line Q E),
      b ≫ q = a ≫ (adjustment R).second.atEnd true ∧
      K.Above q ((inverse R).reindex (g ≫ Covered.unitMap p)) ∧
      K.atEnd false = i ≫ b ∧ K.atEnd true = i ≫ d := by
  have h : d ≫ q = ((inverse R).reindex a).atEnd true :=
    hd.trans ((Category.comp_id a).symm.trans (congrArg (a ≫ ·) (inverse_one R).symm))
  rw [← e]
  exact (alongUnit R g e).lift hF h

end SquareKit.Cubical.SmoothModes.PatchInput

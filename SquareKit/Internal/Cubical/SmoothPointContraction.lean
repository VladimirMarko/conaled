import SquareKit.Internal.Cubical.SmoothPatchInput
import SquareKit.Internal.Cubical.SmoothChainPrefix
import SquareKit.Internal.Cubical.SmoothPointLine
import SquareKit.Internal.Cubical.SmoothBackwards

/-! At the point, sampling splits the unit on all patch inputs.
The two legs of the deformation fix the image of the unit. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {M W : Ordinary.{u}}


namespace PatchInput
open Descent Points
variable {p : M ⟶ W}

def picked (x : PatchInput p here I) : Covered M here I where
  sieve := x.sieve
  covers := x.covers
  val := (sample M x.sieve (𝟙 here) (mem_point x.sieve x.covers _)).app I x.data

theorem picked_unit (p : M ⟶ W) (x : Covered M here I) : picked (Covered.unit p x) = x := by
  refine Covered.ext rfl ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((eta_sample M x.sieve (𝟙 here) (mem_point x.sieve x.covers _)).trans (M.map_id _)) I) x.val

theorem picked_base (x : PatchInput p here I) : atLabel p x.picked.val = x.base := by
  have e := x.over (𝟙 I) (𝟙 here) (mem_point x.sieve x.covers _)
    (.last (Cube.endpoint _ true)) rfl
  exact e.trans (by rw [Category.id_comp]; exact move_id _)

theorem picked_act (x : PatchInput p here I) (k : I ⟶ J) :
    (x.act (𝟙 here) k).picked = x.picked.act (𝟙 here) k := by
  refine Covered.ext rfl ?_
  change _ = move (W := M) _ (𝟙 here) k
  rw [move_here]
  have e := NatTrans.naturality_apply (sample M x.sieve (𝟙 here) (mem_point x.sieve x.covers _)) k x.data
  refine Eq.trans ?_ e
  change x.data.get (k ≫ 𝟙 J) (𝟙 here ≫ 𝟙 here) _ _ _ =
    x.data.get (k ≫ 𝟙 J) (𝟙 here) _ _ _
  simp only [Category.id_comp]

def pick (p : M ⟶ W) : (all p).obj here ⟶ (Covered.all M).obj here where
  app _ := TypeCat.ofHom picked
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := (move_here (P := all p) x k).symm.trans (move_eq x _ _)
    have g := (move_here (P := Covered.all M) x.picked k).symm.trans (Covered.move_eq x.picked _ _)
    exact (congrArg picked h).trans ((picked_act x k).trans g.symm)

theorem unit_pick (p : M ⟶ W) : (Covered.unitMap p).app here ≫ pick p = 𝟙 _ := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact picked_unit p x

def deform (x : PatchInput p here I) (r : Corner I) : PatchInput p here I where
  sieve := x.sieve.pullback (𝟙 here).unop
  covers := SmoothOpenSite.topology.pullback_stable _ x.covers
  base := (W.map (𝟙 here)).app I x.base
  data := prepend x.data (𝟙 here) (mem_point x.sieve x.covers _) r
  over := by
    intro J k Y Z f hf c hc
    exact congrArg (fun d => d.get k f hf c hc) (prepend_over x.data _ p
      (mem_point x.sieve x.covers _) r x.base (PatchOver.map x.over))

theorem deform_start (x : PatchInput p here I) : x.deform (.start I) = x := by
  refine PatchInput.ext (by simp [deform]) (by simp [deform]) ?_
  intro J k Y Z f hf hg c hc
  simp only [deform, prepend_start]
  change x.data.get k (𝟙 here ≫ f) _ c hc = _
  simp only [Category.id_comp]

theorem deform_finish (x : PatchInput p here I) :
    x.deform (.finish I) = Covered.unit p x.picked := by
  refine PatchInput.ext (by simp [deform, Covered.unit, picked]) ?_ ?_
  · change (W.map (𝟙 here)).app I x.base = atLabel p x.picked.val
    rw [picked_base, W.map_id]; rfl
  · intro J k Y Z f hf hg c hc
    simp only [deform, prepend_finish]
    rfl

theorem deform_unit (p : M ⟶ W) (x : Covered M here I) (r : Corner I) :
    (Covered.unit p x).deform r = Covered.unit p x := by
  refine PatchInput.ext (by simp [deform]) (by simp [deform]) ?_
  intro J k Y Z f hf hg c hc
  simp only [deform, Covered.unit, prepend_unit, M.map_id]
  rfl

theorem deform_act (x : PatchInput p here I) (r : Corner I) (k : I ⟶ J) :
    (x.deform r).act (𝟙 here) k = (x.act (𝟙 here) k).deform (r.subst k) := by
  refine PatchInput.ext rfl ?_ ?_
  · simp [act, deform]
  · intro K l U V f hf hg c hc
    change x.data.get (k ≫ l) (𝟙 here) _ (.step (r.subst (k ≫ l)).t (𝟙 here ≫ f)
      (Chain.scale (r.subst (k ≫ l)).s c)) _ =
      x.data.get (k ≫ l) (𝟙 here ≫ 𝟙 here) _ (.step ((r.subst k).subst l).t f
        (Chain.scale ((r.subst k).subst l).s c)) _
    simp only [Category.id_comp, Corner.subst_comp]

/-- From the sample to the common endpoint, or from there to the datum. -/
def leg (b : Bool) (s : Chain.Weight I) : Corner I :=
  if b then ⟨Cube.endpoint _ true, Chain.reverse s, Or.inl rfl⟩
  else ⟨s, Cube.endpoint _ true, Or.inr rfl⟩

theorem leg_subst (b : Bool) (s : Chain.Weight I) (k : I ⟶ J) :
    (leg b s).subst k = leg b (Cube.comp k.unop s) := by
  cases b <;> simp only [leg, Corner.subst, Bool.false_eq_true, ↓reduceIte, Cube.comp_endpoint]
  congr 1
  exact (Category.assoc k.unop s Cube.reversal).symm

def legLine (p : M ⟶ W) (b : Bool) : Line (atPoint (all p)) (atPoint (all p)) where
  val x r := deform x (leg b r)
  natural {_ _ I J} x r f k := by
    let y : PatchInput p here I := x
    change ((all p).obj here).map k (deform y (leg b r)) =
      deform (((all p).obj here).map k y) (leg b (Cube.comp k.unop r))
    have e (z : PatchInput p here I) : ((all p).obj here).map k z = z.act (𝟙 here) k :=
      (move_here (P := all p) z k).symm.trans (move_eq z _ _)
    rw [e, e, deform_act, leg_subst]

theorem legLine_end (p : M ⟶ W) : (legLine p true).atEnd true = 𝟙 _ := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have e : leg true (Cube.endpoint I.unop true) = Corner.start I := by
    simp only [leg, Corner.start, Chain.reverse, Cube.endpoint_reversal, ↓reduceIte]
    rfl
  exact (congrArg (deform (p := p) x) e).trans (deform_start _)

theorem legLine_begin (p : M ⟶ W) :
    (legLine p false).atEnd false = StageFilling.delta (pick p ≫ (Covered.unitMap p).app here) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact deform_finish (p := p) x

theorem legLine_middle (p : M ⟶ W) :
    (legLine p true).atEnd false = (legLine p false).atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  have e : leg true (Cube.endpoint I.unop false) = leg false (Cube.endpoint I.unop true) := by
    simp only [leg, Chain.reverse, Cube.endpoint_reversal, Bool.false_eq_true, ↓reduceIte]
    rfl
  exact congrArg (deform (p := p) x) e

theorem legLine_unit (p : M ⟶ W) (b : Bool) :
    (legLine p b).reindex (StageFilling.delta ((Covered.unitMap p).app here)) =
      Line.const (StageFilling.delta ((Covered.unitMap p).app here)) := by
  apply Line.ext
  intro X I x s
  exact deform_unit p x _

end PatchInput
end SquareKit.Cubical.SmoothModes

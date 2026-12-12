import SquareKit.Internal.Cubical.SmoothPointLine
import SquareKit.Internal.Cubical.SmoothPathStart
import SquareKit.Internal.Cubical.SmoothTreeSize
import SquareKit.Internal.Cubical.CubeProductFunctor

/-! A vertical path stores its base and one value in a fresh cube.
Abstraction and evaluation are inverse and respect parameter changes. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
open Presheaf (dropOpp specializeOpp)
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {A W P Q : Ordinary.{u}}

namespace Vertical
abbrev next (I : Cubeᵒᵖ) := op (Cube.extend I.unop)
abbrev step (k : I ⟶ J) : next I ⟶ next J := (Cube.extensionMap k.unop).op

theorem drop_step (k : I ⟶ J) : dropOpp I ≫ step k = k ≫ dropOpp J :=
  Quiver.Hom.unop_inj (Cube.extensionMap_drop k.unop)

theorem step_graph (k : I ⟶ J) (r : Chain.Weight I) :
    step k ≫ specializeOpp J (Cube.comp k.unop r) = specializeOpp I r ≫ k :=
  Quiver.Hom.unop_inj (Cube.graph_naturality k.unop r)

theorem step_end (k : I ⟶ J) (b : Bool) :
    step k ≫ specializeOpp J (Cube.endpoint _ b) = specializeOpp I (Cube.endpoint _ b) ≫ k := by
  have e := step_graph k (Cube.endpoint _ b)
  rw [Cube.comp_endpoint] at e
  exact e

/-- A path above one base element, with specified values at both ends. -/
@[ext] structure Path (q : A ⟶ W) (a : Bool → (W ⟶ A)) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  base : Value W X I
  body : Value A X (next I)
  over : atLabel q body = move base (𝟙 X) (dropOpp I)
  boundary : ∀ b, move body (𝟙 X) (specializeOpp I (Cube.endpoint _ b)) = atLabel (a b) base

variable {q : A ⟶ W} {a : Bool → (W ⟶ A)}
def Path.act (x : Path q a X I) (f : X ⟶ Y) (k : I ⟶ J) : Path q a Y J where
  base := move x.base f k
  body := move x.body f (step k)
  over := by rw [label_move, x.over, move_move, move_move, Category.id_comp, Category.comp_id, drop_step]
  boundary b := by
    rw [label_move, ← x.boundary, move_move, move_move, Category.id_comp, Category.comp_id, step_end]

theorem Path.act_id (x : Path q a X I) : x.act (𝟙 X) (𝟙 I) = x := by
  refine Path.ext (move_id _) ?_
  change move x.body (𝟙 X) (step (𝟙 I)) = _
  rw [show step (𝟙 I) = 𝟙 (next I) from Quiver.Hom.unop_inj (Cube.extensionMap_id I.unop), move_id]

theorem Path.act_comp (x : Path q a X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    (x.act f k).act g l = x.act (f ≫ g) (k ≫ l) := by
  refine Path.ext (move_move _ _ _ _ _) ?_
  have e : step (k ≫ l) = step k ≫ step l :=
    Quiver.Hom.unop_inj (Cube.extensionMap_comp l.unop k.unop)
  simp only [Path.act, move_move, e]

def paths (q : A ⟶ W) (a : Bool → (W ⟶ A)) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := Path q a x.1 x.2
    map f := TypeCat.ofHom fun t => t.act f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ Path.act_id
    map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => (x.act_comp f.1 f.2 g.1 g.2).symm)
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem Path.move_eq (x : Path q a X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := paths q a) x f k = x.act f k := by
  have e := x.act_comp f (𝟙 I) (𝟙 Y) k
  rw [Category.id_comp, Category.comp_id] at e
  exact e

def proj (q : A ⟶ W) (a : Bool → (W ⟶ A)) : paths q a ⟶ W :=
  transformation (P := paths q a) (W := W) (fun x => x.base)
    (fun x f k => congrArg Path.base (x.move_eq f k).symm)

def Path.eval (x : Path q a X I) (r : Chain.Weight I) : Value A X I :=
  move x.body (𝟙 X) (specializeOpp I r)

theorem Path.eval_over (x : Path q a X I) (r : Chain.Weight I) :
    atLabel q (x.eval r) = x.base := by
  rw [Path.eval, label_move, x.over, move_move, Category.id_comp,
    show dropOpp I ≫ specializeOpp I r = 𝟙 I from
      Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) r), move_id]

theorem Path.eval_move (x : Path q a X I) (r : Chain.Weight I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (x.eval r) f k = (move (W := paths q a) x f k).eval (Cube.comp k.unop r) := by
  rw [x.move_eq]
  simp only [eval, act, move_move, Category.id_comp, Category.comp_id, step_graph]

def introPath (w : P ⟶ W) (L : Line P A) (hL : L.Above q (Line.const w))
    (h : ∀ b, L.atEnd b = w ≫ a b) (x : Value P X I) : Path q a X I where
  base := atLabel w x
  body := L.val (move x (𝟙 X) (dropOpp I)) (Cube.fresh I.unop)
  over := (hL _ _).trans (label_move w x _ _)
  boundary b := by
    rw [L.natural, move_move, Category.id_comp, show dropOpp I ≫
      specializeOpp I (Cube.endpoint _ b) = 𝟙 I from
        Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) (Cube.endpoint _ b)),
      move_id, show Cube.comp (specializeOpp I (Cube.endpoint _ b)).unop (Cube.fresh I.unop) =
        Cube.endpoint _ b from Cube.pair_fresh (Cube.identity I.unop) (Cube.endpoint _ b)]
    exact congrArg (fun d => atLabel d x) (h b)

variable (w : P ⟶ W) (L : Line P A) (hL : L.Above q (Line.const w))
  (h : ∀ b, L.atEnd b = w ≫ a b)

theorem introPath_move (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := paths q a) (introPath w L hL h x) f k = introPath w L hL h (move x f k) := by
  rw [Path.move_eq]
  refine Path.ext (label_move w x f k).symm ?_
  simp only [Path.act, introPath, L.natural, move_move, Category.id_comp, Category.comp_id, drop_step]
  exact congrArg (L.val _) (Cube.extensionMap_fresh k.unop)

def abstractPath : P ⟶ paths q a :=
  transformation (P := P) (W := paths q a) (introPath w L hL h) (introPath_move w L hL h)

theorem eval_intro (x : Value P X I) (r : Chain.Weight I) :
    (introPath w L hL h x).eval r = L.val x r := by
  simp only [Path.eval, introPath, L.natural, move_move, Category.id_comp]
  rw [show dropOpp I ≫ specializeOpp I r = 𝟙 I from
      Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) r), move_id,
      show Cube.comp (specializeOpp I r).unop (Cube.fresh I.unop) = r from
        Cube.pair_fresh (Cube.identity I.unop) r]

theorem recover_body (x : Path q a X I) :
    (move (W := paths q a) x (𝟙 X) (dropOpp I)).eval (Cube.fresh I.unop) = x.body := by
  have e : step (dropOpp I) ≫ specializeOpp (next I) (Cube.fresh I.unop) = 𝟙 (next I) := by
    apply Quiver.Hom.unop_inj
    change Cube.graph (Cube.fresh I.unop) ≫ Cube.extensionMap (Cube.drop I.unop) = 𝟙 _
    apply Cube.pair_ext
    · rw [Category.assoc, Cube.extensionMap_drop, ← Category.assoc, Cube.graph_drop, Category.id_comp]
    · simp
  rw [x.move_eq]
  simp only [Path.eval, Path.act, move_move, Category.id_comp, e, move_id]

def eval (t : P ⟶ paths q a) : Line P A where
  val x r := (atLabel t x).eval r
  natural x r f k := by rw [Path.eval_move (atLabel t x) r f k, label_move]

theorem eval_above (t : P ⟶ paths q a) : (eval t).Above q (Line.const (t ≫ proj q a)) :=
  fun x r => Path.eval_over (atLabel t x) r

theorem eval_end (t : P ⟶ paths q a) (b : Bool) :
    (eval t).atEnd b = (t ≫ proj q a) ≫ a b := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (atLabel t x).boundary b

theorem abstractPath_eval (t : P ⟶ paths q a) :
    abstractPath _ (eval t) (eval_above t) (eval_end t) = t := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine Path.ext rfl ?_
  change (atLabel t (move x (𝟙 X) (dropOpp I))).eval (Cube.fresh I.unop) = _
  rw [label_move]
  exact recover_body _

theorem eval_abstractPath : eval (abstractPath w L hL h) = L := by
  apply Line.ext
  exact fun x r => eval_intro w L hL h x r

theorem eval_reindex (t : P ⟶ paths q a) (σ : Q ⟶ P) :
    eval (σ ≫ t) = (eval t).reindex σ := rfl

theorem abstractPath_reindex (σ : Q ⟶ P) :
    σ ≫ abstractPath w L hL h =
      abstractPath (σ ≫ w) (L.reindex σ) (a := a)
        (fun x r => hL (atLabel σ x) r)
        (fun b => (congrArg (σ ≫ ·) (h b)).trans (Category.assoc _ _ _).symm) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine Path.ext rfl ?_
  exact congrArg (fun y => L.val y (Cube.fresh I.unop)) (label_move σ x (𝟙 X) (dropOpp I)).symm

universe v
theorem small_fibers (hq : SmallFibers.{u,v} q) : SmallFibers.{u,v} (proj q a) := by
  intro X I w
  have h := hq (move w (𝟙 X) (dropOpp I))
  let f : {x : Path q a X I // x.base = w} →
      {z : Value A X (next I) // atLabel q z = move w (𝟙 X) (dropOpp I)} :=
    fun x => ⟨x.val.body, x.val.over.trans (congrArg (fun y => move y (𝟙 X) (dropOpp I)) x.property)⟩
  apply small_of_injective (f := f)
  intro x y e
  exact Subtype.ext (Path.ext (x.property.trans y.property.symm) (congrArg Subtype.val e))

end Vertical
end SquareKit.Cubical.SmoothModes

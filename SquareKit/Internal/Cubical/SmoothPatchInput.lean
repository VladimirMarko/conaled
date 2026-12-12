import SquareKit.Internal.Cubical.SmoothDependentPatch

/-! A single presheaf of patch inputs over all covers. Its unit sends a
cover and a value to the canonical descent datum. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}
variable {M W A : Ordinary.{u}} {p : M ⟶ W}

structure PatchInput (p : M ⟶ W) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  sieve : Sieve X.unop
  covers : sieve ∈ SmoothOpenSite.topology X.unop
  base : Value W X I
  data : Descent M sieve I
  over : PatchOver (Projection.ofMap p) base data

namespace PatchInput

theorem ext {x y : PatchInput p X I} (e : x.sieve = y.sieve) (b : x.base = y.base)
    (h : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf hg) (c : Chain J Y Z) (hc),
      x.data.get k f hf c hc = y.data.get k f hg c hc) : x = y := by
  obtain ⟨S,hs,w,d,hd⟩ := x
  obtain ⟨T,ht,v,g,hg⟩ := y
  change S = T at e
  change w = v at b
  subst T v
  have : d = g := by
    apply Descent.ext
    funext J k Y Z f hf c hc
    exact h k f hf hf c hc
  subst g
  rfl

def act (x : PatchInput p X I) (f : X ⟶ Y) (k : I ⟶ J) : PatchInput p Y J where
  sieve := x.sieve.pullback f.unop
  covers := SmoothOpenSite.topology.pullback_stable f.unop x.covers
  base := move x.base f k
  data := ((Descent.restrict M x.sieve f).app I x.data).cube k
  over := PatchOver.restrict x.over f k

theorem act_id (x : PatchInput p X I) : x.act (𝟙 X) (𝟙 I) = x := by
  refine ext (by simp [act]) (move_id _) ?_
  intro J k Y Z f hf hg c hc
  change x.data.get (𝟙 I ≫ k) (𝟙 X ≫ f) hf c hc = _
  simp only [Category.id_comp]

theorem act_comp (x : PatchInput p X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    (x.act f k).act g l = x.act (f ≫ g) (k ≫ l) := by
  refine ext (by simp [act, Sieve.pullback_comp]) (move_move _ _ _ _ _) ?_
  intro R m U V i hi hj c hc
  change x.data.get (k ≫ l ≫ m) (f ≫ g ≫ i) hi c hc =
    x.data.get ((k ≫ l) ≫ m) ((f ≫ g) ≫ i) hj c hc
  simp only [Category.assoc]

def all (p : M ⟶ W) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := PatchInput p x.1 x.2
    map f := TypeCat.ofHom fun t => t.act f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ act_id
    map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => (act_comp x f.1 f.2 g.1 g.2).symm)
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem move_eq (x : PatchInput p X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := all p) x f k = x.act f k := by
  have e := x.act_comp f (𝟙 I) (𝟙 Y) k
  rw [Category.id_comp, Category.comp_id] at e
  exact e

def post {N : Ordinary.{u}} {q : N ⟶ W} {α : M ⟶ N} (e : α ≫ q = p)
    (x : PatchInput p X I) : PatchInput q X I where
  sieve := x.sieve
  covers := x.covers
  base := x.base
  data := Descent.map α x.data
  over := by
    intro J k Y Z f hf c hc
    exact (congrArg (fun t => atLabel t (x.data.get k f hf c hc)) e).trans
      (x.over k f hf c hc)

theorem post_act {N : Ordinary.{u}} {q : N ⟶ W} {α : M ⟶ N} (e : α ≫ q = p)
    (x : PatchInput p X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (post e x).act f k = post e (x.act f k) := by
  refine ext rfl rfl ?_
  intros
  rfl

def postMap {N : Ordinary.{u}} {q : N ⟶ W} {α : M ⟶ N} (e : α ≫ q = p) : all p ⟶ all q :=
  transformation (P := all p) (W := all q) (fun x => post e x)
    (fun x f k => (move_eq _ _ _).trans
      ((post_act e x f k).trans (congrArg (post e) (move_eq x f k).symm)))

def apply (R : Patching (Projection.ofMap p)) : all p ⟶ M :=
  transformation (P := all p) (W := M) (fun x => R.patch x.covers x.base x.data x.over)
    (fun x f k => by
      refine (R.patch_move x.covers x.base x.data x.over f k).trans ?_
      exact congrArg (fun y : PatchInput p _ _ => R.patch y.covers y.base y.data y.over)
        (move_eq x f k).symm)

end PatchInput

@[ext] structure Covered (M : Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  sieve : Sieve X.unop
  covers : sieve ∈ SmoothOpenSite.topology X.unop
  val : Value M X I

namespace Covered

def act (x : Covered M X I) (f : X ⟶ Y) (k : I ⟶ J) : Covered M Y J :=
  ⟨_, SmoothOpenSite.topology.pullback_stable f.unop x.covers, move x.val f k⟩

theorem act_id (x : Covered M X I) : x.act (𝟙 X) (𝟙 I) = x :=
  Covered.ext (by simp [act]) (move_id _)

theorem act_comp (x : Covered M X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    (x.act f k).act g l = x.act (f ≫ g) (k ≫ l) :=
  Covered.ext (by simp [act, Sieve.pullback_comp]) (move_move _ _ _ _ _)

def all (M : Ordinary.{u}) : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := Covered M x.1 x.2
    map f := TypeCat.ofHom fun t => t.act f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ act_id
    map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => (act_comp x f.1 f.2 g.1 g.2).symm)
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem move_eq (x : Covered M X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := all M) x f k = x.act f k := by
  have e := x.act_comp f (𝟙 I) (𝟙 Y) k
  rw [Category.id_comp, Category.comp_id] at e
  exact e

def unit (p : M ⟶ W) (x : Covered M X I) : PatchInput p X I :=
  ⟨x.sieve, x.covers, atLabel p x.val, Descent.unit x.sieve x.val,
    PatchOver.unit (Projection.ofMap p) _ _⟩

theorem unit_act (p : M ⟶ W) (x : Covered M X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (unit p x).act f k = unit p (x.act f k) := by
  refine PatchInput.ext rfl (label_move p x.val f k).symm ?_
  intro K l U V g hg hg' c hc
  change move x.val ((f ≫ g) ≫ c.path) (k ≫ l) = move (move x.val f k) (g ≫ c.path) l
  rw [move_move, Category.assoc]

def unitMap (p : M ⟶ W) : all M ⟶ PatchInput.all p :=
  transformation (P := all M) (W := PatchInput.all p) (unit p)
    (fun x f k => (PatchInput.move_eq _ _ _).trans
      ((unit_act p x f k).trans (congrArg (unit p) (move_eq x f k).symm)))

def forget (M : Ordinary.{u}) : all M ⟶ M :=
  transformation (P := all M) (W := M) (fun x => x.val)
    (fun x f k => congrArg Covered.val (move_eq x f k).symm)

def inverseLine {N : Ordinary.{u}} (q : M ⟶ N) {p : N ⟶ W} (R : Patching (Projection.ofMap p)) :
    Line (all M) N where
  val x r := R.inverse _ x.covers (atLabel q x.val) r
  natural x r f k := by
    refine (R.inverse_move _ _ _ _ f k).trans ?_
    refine Eq.trans ?_ (congrArg (fun y : Covered M _ _ =>
      R.inverse _ y.covers (atLabel q y.val) (Cube.comp k.unop r)) (move_eq x f k).symm)
    simp only [act, label_move]
end Covered
end SquareKit.Cubical.SmoothModes

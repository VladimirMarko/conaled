import SquareKit.Internal.Cubical.SmoothDecoderChange
import SquareKit.Internal.Cubical.SmoothVerticalPath
import SquareKit.Internal.Cubical.SmoothMixedCharts

/-! Use a fresh cube coordinate to read a line in any mixed context
on the raised representable of a parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Decoding
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
open IndexedTree
open Charts
open Vertical
open Presheaf (dropOpp)
variable {Γ Δ : Base.{u}} {Ξ : Large.{u}} {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
    {P Q : Ordinary.{u+1}}

abbrev rep (X : Siteᵒᵖ) (I : Cubeᵒᵖ) := representable.{u} (X.unop,I.unop)
abbrev probe (X : Siteᵒᵖ) (I : Cubeᵒᵖ) :=
  raise.{u,u+1}.obj (presentation.functor.obj (rep X I))
abbrev center (X : Siteᵒᵖ) (I : Cubeᵒᵖ) : Value (probe.{u} X I) X I :=
  ⟨⟨𝟙 _⟩⟩
abbrev arrow (f : X ⟶ Y) (k : I ⟶ J) : rep.{u} Y J ⟶ rep X I :=
  representableMap (f.unop,k.unop)
abbrev pre (f : X ⟶ Y) (k : I ⟶ J) : probe.{u} Y J ⟶ probe X I :=
  raise.map (presentation.functor.map (arrow f k))

theorem move_rep (z : Value (probe.{u} X I) Y J) {Z : Siteᵒᵖ} {K : Cubeᵒᵖ}
    (f : Y ⟶ Z) (k : J ⟶ K) :
    move z f k = ⟨⟨(f.unop ≫ z.down.down.1,k.unop ≫ z.down.down.2)⟩⟩ := by
  apply ULift.ext
  apply ULift.ext
  change (𝟙 _ ≫ (f.unop ≫ z.down.down.1), k.unop ≫ (𝟙 _ ≫ z.down.down.2)) = _
  simp

def generic (X : Siteᵒᵖ) (I : Cubeᵒᵖ) : Line (probe.{u} X I) (probe X (next I)) where
  val z r := ⟨⟨(z.down.down.1, Cube.pair z.down.down.2 r)⟩⟩
  natural z r f k := by
    rw [move_rep z]
    refine (move_rep.{u} (X := X) (I := next I) ⟨⟨(z.down.down.1,Cube.pair z.down.down.2 r)⟩⟩ f k).trans ?_
    exact congrArg (fun t => ULift.up (ULift.up (f.unop ≫ z.down.down.1,t)))
      (Cube.comp_pair k.unop z.down.down.2 r)

def inspect (x : Value P X I) : probe.{u} X I ⟶ P :=
  transformation (P := probe X I) (W := P)
    (fun z => move x z.down.down.1.op z.down.down.2.op) (by
      intro Z R J M z f k
      rw [move_move,move_rep z]
      rfl)

theorem inspect_center (x : Value P X I) : atLabel (inspect x) (center X I) = x := move_id x

theorem inspect_move (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    inspect (move x f k) = pre f k ≫ inspect x := by
  apply NatTrans.ext
  funext Z
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro z
  exact move_move x f k z.down.down.1.op z.down.down.2.op

theorem inspect_post (s : Q ⟶ P) (x : Value Q X I) :
    inspect (atLabel s x) = inspect x ≫ s := by
  apply NatTrans.ext
  funext Y
  apply NatTrans.ext
  funext J
  apply ConcreteCategory.hom_ext
  intro z
  exact (label_move s x z.down.down.1.op z.down.down.2.op).symm

abbrev big (Ξ : Large.{u}) := presentation.functor.obj Ξ
abbrev point (w : Value (big Ξ) X I) := chart (Ξ.elementsMk (op (X.unop,I.unop)) w)

theorem point_center (w : Value (big Ξ) X I) :
    atLabel (presentation.functor.map (point w)) (center X I) = w :=
  ConcreteCategory.congr_hom (Ξ.map_id (op (X.unop,I.unop))) w

abbrev body (K : Line P (big Ξ)) (x : Value P X I) :=
  K.val (move x (𝟙 X) (dropOpp I)) (Cube.fresh I.unop)

theorem read_body (K : Line P (big Ξ)) (x : Value P X I) :
    K.reindex (inspect x) = (generic X I).post (presentation.functor.map (point (body K x))) := by
  apply Line.ext
  intro Y J z r
  let f := z.down.down.1.op
  let k : next I ⟶ J := Quiver.Hom.op (Cube.pair z.down.down.2 r)
  refine Eq.trans (b := move (K.val (move x (𝟙 X) (dropOpp I)) (Cube.fresh I.unop)) f k) ?_ ?_
  · rw [K.natural,move_move,Category.id_comp]
    have d : dropOpp I ≫ k = z.down.down.2.op := Quiver.Hom.unop_inj (Cube.pair_drop _ _)
    have p : Cube.comp k.unop (Cube.fresh I.unop) = r := Cube.pair_fresh _ _
    rw [d,p]
    rfl
  · let g : op (X.unop,(next I).unop) ⟶ op (Y.unop,(next I).unop) := Quiver.Hom.op (f.unop,𝟙 _)
    let t : op (Y.unop,(next I).unop) ⟶ op (Y.unop,J.unop) := Quiver.Hom.op (𝟙 _,k.unop)
    have p : g ≫ t = Quiver.Hom.op (f.unop,k.unop) := by
      apply Quiver.Hom.unop_inj
      change (𝟙 _ ≫ f.unop,k.unop ≫ 𝟙 _) = _
      simp
    exact ConcreteCategory.congr_hom ((Ξ.map_comp g t).symm.trans (congrArg Ξ.map p)) (body K x)

theorem generic_pre (f : X ⟶ Y) (k : I ⟶ J) :
    (generic.{u} X I).reindex (pre f k) = (generic Y J).post (pre f (step k)) := by
  apply Line.ext
  intro Z R z r
  apply ULift.ext
  apply ULift.ext
  apply Prod.ext
  · rfl
  · change Cube.pair (z.down.down.2 ≫ k.unop) r =
      (Cube.pair z.down.down.2 r : R.unop ⟶ Cube.extend J.unop) ≫ Cube.extensionMap k.unop
    apply Cube.pair_ext
    · rw [Category.assoc, Cube.extensionMap_drop, ← Category.assoc, Cube.pair_drop_cat, Cube.pair_drop_cat]
    · rw [Category.assoc, Cube.extensionMap_fresh, Cube.pair_fresh_cat, Cube.pair_fresh_cat]
end SquareKit.Cubical.SmoothModes.Mixed.Decoding

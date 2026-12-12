import SquareKit.Internal.Cubical.SmoothFilling

/-! The subobject where an extent is full and its pullback under substitution. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {P Q : Ordinary.{u}}

namespace Extent
variable (φ : Extent P)
abbrev Part (φ : Extent P) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) :=
  {x : Value P X I // Face.Full (φ.val x)}

def act (x : Part φ X I) (f : X ⟶ Y) (k : I ⟶ J) : Part φ Y J :=
  ⟨move x.val f k, by rw [← φ.natural]; exact Face.full_substitute _ _ x.property⟩

def part : Ordinary.{u} :=
  Functor.curry.obj ({
    obj x := Part φ x.1 x.2
    map f := TypeCat.ofHom fun x => act φ x f.1 f.2
    map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (move_id x.val)
    map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (move_move x.val f.1 f.2 g.1 g.2).symm
  } : Siteᵒᵖ × Cubeᵒᵖ ⥤ Type u)

theorem part_move (x : Part φ X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := φ.part) x f k = act φ x f k := by
  apply Subtype.ext
  change move (move x.val f (𝟙 I)) (𝟙 Y) k = move x.val f k
  rw [move_move, Category.comp_id, Category.id_comp]

def incl : φ.part ⟶ P :=
  transformation (P := φ.part) (W := P) (fun x => x.val)
    (fun x f k => congrArg Subtype.val (φ.part_move x f k).symm)

theorem incl_full : (φ.reindex φ.incl).Full := fun x => x.property

instance : Mono φ.incl :=
  (NatTrans.mono_iff_mono_app _).mpr fun _ => (NatTrans.mono_iff_mono_app _).mpr fun _ =>
    (mono_iff_injective _).mpr Subtype.val_injective

def into (s : Q ⟶ P) (h : (φ.reindex s).Full) : Q ⟶ φ.part :=
  transformation (P := Q) (W := φ.part) (fun x => ⟨atLabel s x, h x⟩) (by
    intro X Y I J x f k
    rw [part_move]
    exact Subtype.ext (label_move s x f k).symm)

theorem into_incl (s : Q ⟶ P) (h : (φ.reindex s).Full) : φ.into s h ≫ φ.incl = s := rfl

def along (s : Q ⟶ P) : (φ.reindex s).part ⟶ φ.part :=
  φ.into ((φ.reindex s).incl ≫ s) (φ.reindex s).incl_full

theorem along_square (s : Q ⟶ P) :
    IsPullback (φ.along s) (φ.reindex s).incl φ.incl s := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun _ _ h => Subtype.ext h.2, ?_⟩
  intro x y h
  change x.val = atLabel s y at h
  have t : Face.Full (φ.val (atLabel s y)) := h ▸ x.property
  exact ⟨⟨y, t⟩, Subtype.ext h.symm, rfl⟩
end Extent
end SquareKit.Cubical.SmoothModes

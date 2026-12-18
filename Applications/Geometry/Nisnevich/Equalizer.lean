import Applications.Geometry.Nisnevich.Support
import SquareKit.SheafifiedRepresentable

/-! The smooth-site obstruction to exactness. A pair with no nonempty
smooth equalizing test gives an empty-covered equalizer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite SquareKit.SheafifiedRepresentable
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u
variable {S T : Scheme.{u}} {X Y : SmoothSite S}

variable [CompactSpace S] [QuasiSeparatedSpace S]

def emptyTest (X : SmoothSite S) := openObj X ⊥ isCompact_empty

instance : IsEmpty (emptyTest X).left := ⟨fun x => x.property⟩

def fromEmpty (X Y : SmoothSite S) [IsEmpty X.left] : X ⟶ Y :=
  MorphismProperty.Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)

omit [CompactSpace S] [QuasiSeparatedSpace S] in
theorem empty_ext [IsEmpty X.left] (a b : X ⟶ Y) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact isInitialOfIsEmpty.hom_ext _ _

def emptyEqualizer (f g : X ⟶ Y)
    (h : ∀ (U : SmoothSite S) (k : U ⟶ X), k ≫ f = k ≫ g → IsEmpty U.left) :
    IsLimit (Fork.ofι (fromEmpty (emptyTest X) X)
      (empty_ext (fromEmpty (emptyTest X) X ≫ f) (fromEmpty (emptyTest X) X ≫ g))) := by
  letI (s : Fork f g) : IsEmpty s.pt.left := h _ s.ι s.condition
  refine Fork.IsLimit.mk _ (fun s => fromEmpty _ _) ?_ ?_
  · intro s; exact empty_ext _ _
  · intro s m hm; exact empty_ext _ _

abbrev kan (b : T ⟶ S) :=
  Functor.sheafPullbackConstruction.sheafPullback (baseChange b) (Type (u + 1))
    (topology S) (topology T)

/-- Comparison is natural in the smooth test, including the two sections. -/
def kanRepresentable (b : T ⟶ S) :
    embed (topology S) ⋙ kan b ≅ baseChange b ⋙ embed (topology T) :=
  comparison _ _ (baseChange b) (restrictAdjunction b)

theorem obstruction (b : T ⟶ S) (f g : X ⟶ Y)
    (h : ∀ (U : SmoothSite S) (k : U ⟶ X), k ≫ f = k ≫ g → IsEmpty U.left)
    (hx : Nonempty ((baseChange b).obj X).left)
    (eq : (baseChange b).map f = (baseChange b).map g) :
    ¬ PreservesLimit (parallelPair ((embed (topology S)).map f)
      ((embed (topology S)).map g)) (kan b) :=
  fails_equalizer _ _ (baseChange b) (restrictAdjunction b) _ (emptyEqualizer f g h)
    (bot_cover_iff.mpr inferInstance) (fun t => (bot_cover_iff.mp t).false hx.some) eq

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich

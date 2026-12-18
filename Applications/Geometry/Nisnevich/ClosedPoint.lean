import Applications.Geometry.Nisnevich.Equalizer
import Applications.Geometry.Nisnevich.Quadratic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The zero and coordinate sections of the relative affine line have empty
smooth equalizer over the line. Their pullbacks to the origin coincide. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
open CategoryTheory CategoryTheory.Limits SquareKit.SheafifiedRepresentable
open AlgebraicGeometry.Nisnevich.Quadratic
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich.ClosedPoint

def origin : Spec (.of ℚ) ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

instance : IsClosedImmersion origin :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) (fun q => ⟨Polynomial.C q, by simp⟩)

@[reassoc] lemma origin_comp : origin ≫ structureMap = 𝟙 _ := by
  unfold origin structureMap
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext q
  simp [Polynomial.algebraMap_eq]

lemma origin_ne_generic (x : Spec (.of ℚ)) : origin x ≠ genericPoint line := by
  rw [genericPoint_eq_bot_of_affine]
  intro h
  have ht : (Polynomial.X : Polynomial ℚ) ∈ (origin x).asIdeal := by
    change Polynomial.evalRingHom (0 : ℚ) Polynomial.X ∈ x.asIdeal
    simp
  rw [h] at ht
  exact Polynomial.X_ne_zero ht

abbrev source := mk (𝟙 line)
abbrev relative := (baseChange structureMap).obj target

def graph (f : line ⟶ line) (hf : f ≫ structureMap = structureMap) : source ⟶ relative :=
  MorphismProperty.Over.homMk
    (pullback.lift (f := structureMap) (g := structureMap) f (𝟙 line) (hf.trans (Category.id_comp _).symm))
    (pullback.lift_snd _ _ _)

def coordinate : source ⟶ relative := graph (𝟙 _) (by simp)
def zero : source ⟶ relative := graph (structureMap ≫ origin) (by simp [origin_comp])

lemma no_test (U : SmoothSite line) (k : U ⟶ source) (h : k ≫ coordinate = k ≫ zero) :
    IsEmpty U.left := by
  have hk : k.left = U.hom := by simpa [source, mk] using MorphismProperty.Over.w k
  have e := congrArg (fun f => f.left ≫ pullback.fst structureMap structureMap) h
  change (k.left ≫ coordinate.left) ≫ pullback.fst structureMap structureMap =
    (k.left ≫ zero.left) ≫ pullback.fst structureMap structureMap at e
  rw [Category.assoc, Category.assoc] at e
  simp [coordinate, zero, graph, hk] at e
  refine ⟨fun x => ?_⟩
  obtain ⟨y, hy⟩ := ((genericPoint_spec line).mem_open_set_iff U.hom.isOpenMap.isOpen_range).mpr
    ⟨_, trivial, x, rfl⟩
  have e' : U.hom = U.hom ≫ structureMap ≫ origin := (Category.comp_id _).symm.trans e
  rw [e'] at hy
  exact origin_ne_generic _ hy

lemma coincide : (baseChange origin).map coordinate = (baseChange origin).map zero := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp only [baseChange, MorphismProperty.Over.pullback_map_left, pullback.lift_fst]
    have h : pullback.fst source.hom origin = pullback.snd source.hom origin ≫ origin := by
      simpa [source, mk] using pullback.condition (f := source.hom) (g := origin)
    rw [h]
    apply pullback.hom_ext
    · simp [coordinate, zero, graph, target, mk, origin_comp_assoc]
    · simp [coordinate, zero, graph, target, mk]
  · simp [baseChange]

lemma inhabited : Nonempty ((baseChange origin).obj source).left := by
  let a : Spec (.of ℚ) ⟶ pullback source.hom origin :=
    pullback.lift origin (𝟙 _) (by simp [mk])
  exact ⟨a (⊥ : PrimeSpectrum ℚ)⟩

theorem fails :
    ¬ PreservesLimit (parallelPair ((embed (topology line)).map coordinate)
      ((embed (topology line)).map zero)) (kan origin) :=
  obstruction origin coordinate zero no_test inhabited coincide

theorem not_left_exact : ¬ PreservesFiniteLimits (kan origin) := by
  intro h
  exact fails inferInstance

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich.ClosedPoint

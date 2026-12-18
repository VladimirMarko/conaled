import Applications.Geometry.Nisnevich.InverseImage
import Applications.Geometry.Nisnevich.ClosedPoint

/-! The quadratic cover supplies a local existential over the line.
The projection and the punctured inclusion test successive inverse images. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Motivic
open AlgebraicGeometry.Nisnevich.Quadratic
open AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
open SquareKit SquareKit.SheafPredicate SquareKit.SheafifiedRepresentable
namespace Examples.NisnevichInverseImage

example : inverseImage (𝟙 line) (Type 1) ≅ 𝟭 _ := inverseImageId _
example : inverseImage structureMap (Type 1) ⋙ inverseImage punctured.ι (Type 1) ≅
    inverseImage (punctured.ι ≫ structureMap) (Type 1) :=
  inverseImageComp _ _ _

abbrev j := topology (Spec (.of ℚ))
abbrev y := embed j
local instance : HasBinaryCoproduct (y.obj (siteMembers false)) (y.obj (siteMembers true)) :=
  (Sheaf.instHasColimitsOfShape (J := j) (D := Type 1) (K := Discrete WalkingPair)).has_colimit _

abbrev witnesses := y.obj (siteMembers false) ⨿ y.obj (siteMembers true)

def projection : witnesses ⟶ y.obj target :=
  coprod.desc (y.map (siteArrows false)) (y.map (siteArrows true))

def branch : ∀ i, y.obj (siteMembers i) ⟶ witnesses
  | false => coprod.inl
  | true => coprod.inr

lemma local_cover :
    (SheafImage.localImage ⊤ projection).obj (op target) (sections j target _ (𝟙 _)) := by
  apply j.superset_covering _ (Precoverage.generate_mem_toGrothendieck siteCover)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  refine ⟨sections j _ _ (branch i), trivial, ?_⟩
  rw [sections_app, sections_map, Category.comp_id]
  cases i <;> simp [branch, projection]

lemma top_closed : Closed (A := witnesses) ⊤ := by
  apply (Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).mp witnesses.property)).mpr
  intros
  trivial

def overLine : (postcompose structureMap).obj ClosedPoint.source ⟶ target :=
  MorphismProperty.Over.homMk (𝟙 line) rfl

theorem transported_cover :
    (SheafImage.localImage
      (transport (geometric structureMap).inverseImage _ top_closed)
      ((geometric structureMap).inverseImage.map projection)).obj (op ClosedPoint.source)
        (sections j _ _ (y.map overLine)) := by
  apply (localImage_iff structureMap _ top_closed projection _ _).mpr
  have h := SheafImage.restrict ⊤ projection overLine.op local_cover
  rw [sections_map, Category.comp_id] at h
  exact h

example : ¬ PreservesFiniteLimits (kan ClosedPoint.origin) := ClosedPoint.not_left_exact

/-- The open t ≠ 1 is true everywhere after restricting to that open. -/
theorem on_punctured (A : Sheaf (topology line) (Type 1)) :
    transport (geometric punctured.ι).inverseImage _ (overOpen_closed A punctured) = ⊤ := by
  rw [transport_overOpen]
  ext U x
  exact iff_true_intro (fun y => (U.unop.hom y).property)

/-- It is false on the identity test before changing base. -/
theorem off_punctured (A : Sheaf (topology line) (Type 1))
    (x : A.obj.obj (op ClosedPoint.source)) :
    ¬ (overOpen A punctured).obj (op ClosedPoint.source) x := by
  intro h
  have hu : onePoint (⊥ : PrimeSpectrum ℚ) ∈ (punctured : Set line)ᶜ := by
    rw [← onePoint_range]
    exact Set.mem_range_self _
  exact hu (h _)

example : ¬ (overOpen ((embed (topology line)).obj ClosedPoint.source) punctured).obj
    (op ClosedPoint.source) (sections _ _ _ (𝟙 _)) := off_punctured _ _

end Examples.NisnevichInverseImage

import SquareKit.FormalOpenKan

/-! Two maps out of a thickened line with equal reduction. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.FormalOpen
open CategoryTheory Opposite SquareKit SquareKit.FormalOpen
open SmoothAlgebra SmoothPresentationSite EuclideanOpen
open SmoothGeometricKL

abbrev line := full 1

def displaced : dualChart line ⟶ ordinary.obj line :=
  (lineEquiv (dualChart line)).symm
    (lineEquiv (dualChart line) (projection (dualChart line)) +
      (eps (code line)).val)

theorem line_counit (X : Formal) (g : X ⟶ ordinary.obj line) :
    lineEquiv (ordinary.obj X.base) (adj.counit.app X ≫ g) =
      smoothMap X.augment (lineEquiv X g) := by
  exact (line_comp (adj.counit.app X) g).trans
    (congrArg (fun f => smoothMap (Quiver.Hom.unop f) (lineEquiv X g)) (counit X))

theorem same_restriction : adj.counit.app (dualChart line) ≫ displaced =
    adj.counit.app (dualChart line) ≫ projection (dualChart line) := by
  apply (lineEquiv (ordinary.obj line)).injective
  refine (line_counit _ displaced).trans (Eq.trans ?_ (line_counit (dualChart line) (projection (dualChart line))).symm)
  rw [displaced, Equiv.apply_symm_apply, Hom.map_add]
  have h : smoothMap (dualChart line).augment ((eps (code line)).val) = 0 :=
    dualLift_eps (code line) (code line) (𝟙 (code line)) ⟨0, by simp⟩
  rw [h, add_zero]

theorem mixed_ne : displaced ≠ projection (dualChart line) := by
  intro e
  have h := congrArg (lineEquiv (dualChart line)) e
  rw [displaced, Equiv.apply_symm_apply, add_eq_left] at h
  have eq : DualNumber.eps = (0 : DualNumber (Carrier (code line))) := by
    calc
      _ = dualToActual (code line) ((eps (code line)).val) :=
        (Presentation.toDual_eps _).symm
      _ = _ := by rw [h]; exact map_zero (dualToActual (code line)).toAlgHom
  have bad : (1 : Carrier (code line)) = 0 := congrArg TrivSqZeroExt.snd eq
  let m := (Localization.toOpen line.defining).toAlgHom
  have bad' := congrArg m bad
  have zero := (map_one m).symm.trans (bad'.trans (map_zero m))
  exact one_ne_zero (α := ℝ) (congrArg (fun a => a.val ((fullPoints 1).symm 0)) zero)

theorem same_reduction : reduction.map displaced =
    reduction.map (projection (dualChart line)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact (adj.counit.naturality displaced).trans
    (same_restriction.trans (adj.counit.naturality (projection (dualChart line))).symm)

theorem projection_not_natural :
    ¬ ∀ (X Y : Formal) (f : X ⟶ Y),
      f ≫ projection Y = projection X ≫ ordinary.map (reduction.map f) := by
  intro h
  have a := h _ _ displaced
  have b := h _ _ (projection (dualChart line))
  rw [same_reduction] at a
  exact mixed_ne (a.trans b.symm)

open SimplicialPresheaf

example : (Kan.restrict.{0,0,0} ordinary).obj (SimplicialPresheaf.repr (ordinary.obj line)) ≅
    SimplicialPresheaf.repr line := recover line

/-- A compatible pair of generalized points gives an actual point of the overlap. -/
example (U : Domain) (g h : freeAlgebra U.dimension)
    (f : dualChart line ⟶ ordinary.obj (subdomain U g))
    (k : dualChart line ⟶ ordinary.obj (subdomain U h))
    (e : f ≫ ordinary.map (subInclusion U g) = k ≫ ordinary.map (subInclusion U h)) :
    ∃ t : dualChart line ⟶ ordinary.obj (overlap U g h),
      t ≫ ordinary.map (overlapLeft U g h) = f ∧
      t ≫ ordinary.map (overlapRight U g h) = k :=
  ⟨(overlap_pullback U g h).lift f k e, (overlap_pullback U g h).lift_fst f k e,
    (overlap_pullback U g h).lift_snd f k e⟩

example (F G : PSh.{0,0,0} (C := Domain)) :
    (F ⟶ G) ≃ ((Kan.restrict reduction).obj F ⟶ (Kan.restrict reduction).obj G) :=
  rightFullyFaithful.homEquiv

end Examples.FormalOpen

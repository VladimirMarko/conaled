import SquareKit.FormalOpenLift
import Examples.FormalOpen

/-! Vary the open and displace its coordinate in the nilpotent direction. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.FormalOpen
open CategoryTheory SquareKit SquareKit.FormalOpen SmoothPresentationSite
open EuclideanOpen SmoothAlgebra SmoothGeometricKL

variable (g : freeAlgebra line.dimension)

private abbrev source := dualChart (subdomain line g)

private def shift : source g ⟶ ordinary.obj line :=
  (lineEquiv _).symm (lineEquiv _ (projection (source g) ≫ ordinary.map (subInclusion line g)) +
    (eps (code (subdomain line g))).val)

private theorem reduced_shift :
    adj.counit.app (source g) ≫ shift g = ordinary.map (subInclusion line g) := by
  have hi := zero_base (source g)
  apply (lineEquiv _).injective
  erw [line_counit (source g) (shift g),shift,Equiv.apply_symm_apply,Hom.map_add]
  have hz : smoothMap (source g).augment (eps (code (subdomain line g))).val = 0 :=
    dualLift_eps (code (subdomain line g)) (code (subdomain line g))
      (𝟙 (code (subdomain line g))) ⟨0,by simp⟩
  erw [hz,add_zero,← line_counit (source g)]
  erw [← Category.assoc,hi,Category.id_comp]
  rfl

example : ∃! k : source g ⟶ ordinary.obj (subdomain line g),
    k ≫ ordinary.map (subInclusion line g) = shift g ∧
      adj.counit.app (source g) ≫ k = 𝟙 (ordinary.obj (subdomain line g)) :=
  lift_open g _ _ ((Category.id_comp _).trans (reduced_shift g).symm)

/-- Transport the whole displaced chart through any chosen inverse branch. -/
example {U : Domain} (s : freeAlgebra U.dimension) (p : U ⟶ line)
    (e : subdomain U s ≅ subdomain line g)
    (he : subInclusion U s ≫ p = e.hom ≫ subInclusion line g) :
    ∃! k : source g ⟶ ordinary.obj U,
      k ≫ ordinary.map p = shift g ∧
      adj.counit.app (source g) ≫ k =
        ordinary.map e.inv ≫ ordinary.map (subInclusion U s) := by
  apply lift_branch s g p e he
  refine Eq.trans ?_ (reduced_shift g).symm
  rw [← ordinary.map_comp,he,← ordinary.map_comp,e.inv_hom_id_assoc]

/-- The displacement survives on every inhabited subdomain. -/
example (a : Points (subdomain line g)) :
    shift g ≠ projection (source g) ≫ ordinary.map (subInclusion line g) := by
  intro h
  have he := congrArg (lineEquiv (source g)) h
  rw [shift,Equiv.apply_symm_apply,add_eq_left] at he
  let A := code (subdomain line g)
  have hz : DualNumber.eps = (0 : DualNumber (Carrier A)) := by
    calc
      _ = dualToActual A (eps A).val := (Presentation.toDual_eps _).symm
      _ = _ := by rw [show (eps A).val = 0 from he]; exact map_zero (dualToActual A).toAlgHom
  have bad : (1 : Carrier A) = 0 := congrArg TrivSqZeroExt.snd hz
  let p := (Localization.realPoints (subdomain line g).defining).symm a
  exact one_ne_zero ((map_one p.toAlgHom).symm.trans
    ((congrArg p.toAlgHom bad).trans (map_zero p.toAlgHom)))

end Examples.FormalOpen

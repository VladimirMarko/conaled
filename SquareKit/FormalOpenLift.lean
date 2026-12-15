import SquareKit.FormalOpen

/-! Lifting maps through ordinary open restrictions along the reduction counit. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.FormalOpen
open CategoryTheory Opposite SmoothAlgebra SmoothPresentationSite EuclideanOpen
open SmoothAlgebra.Localization

variable {X : Formal} {U V : Domain}

theorem zero_base (X : Formal) :
    adj.counit.app X ≫ projection X = 𝟙 (ordinary.obj X.base) := by
  apply InducedCategory.homEquiv.injective
  change underlying.map (adj.counit.app X) ≫ X.lift.op = (𝟙 (code X.base)).op
  rw [counit]
  exact congrArg Quiver.Hom.op X.split

theorem unit_iff (s : Carrier X.algebra) :
    IsUnit s ↔ IsUnit (smoothMap X.augment s) := by
  refine ⟨fun h => h.map (smoothMap X.augment).toAlgHom,fun h => ?_⟩
  have hu := h.map (smoothMap X.lift).toAlgHom
  have e := (X.nil s).isUnit_add_left_of_commute hu (Commute.all _ _)
  change IsUnit (smoothMap X.lift (smoothMap X.augment s) + (s - smoothMap X.lift (smoothMap X.augment s))) at e
  rwa [add_sub_cancel] at e

variable (g : freeAlgebra U.dimension)

private theorem cancel_open (a b : X ⟶ ordinary.obj (subdomain U g))
    (h : a ≫ ordinary.map (subInclusion U g) = b ≫ ordinary.map (subInclusion U g)) :
    a = b := by
  apply InducedCategory.homEquiv.injective
  apply Quiver.Hom.unop_inj
  apply sub_unique U.defining g
  rw [← nested_pullback]
  exact congrArg (fun k => (underlying.map k).unop) h

private theorem unit_of_factor (a : X ⟶ ordinary.obj U)
    (b : X ⟶ ordinary.obj (subdomain U g))
    (h : b ≫ ordinary.map (subInclusion U g) = a) :
    IsUnit (smoothMap (underlying.map a).unop (element U g)) := by
  subst a
  change IsUnit (smoothMap (underlying.map b).unop
    (Localization.pullback (subInclusion U g) (element U g)))
  rw [nested_pullback]
  exact (nested_unit U.defining g).map (smoothMap (underlying.map b).unop).toAlgHom

theorem lift_open (f : X ⟶ ordinary.obj U)
    (b : ordinary.obj X.base ⟶ ordinary.obj (subdomain U g))
    (h : b ≫ ordinary.map (subInclusion U g) = adj.counit.app X ≫ f) :
    ∃! k : X ⟶ ordinary.obj (subdomain U g),
      k ≫ ordinary.map (subInclusion U g) = f ∧ adj.counit.app X ≫ k = b := by
  have hu := unit_of_factor g _ b h
  erw [underlying.map_comp (adj.counit.app X) f,counit X] at hu
  have s := (unit_iff (X := X) (smoothMap (underlying.map f).unop (element U g))).mpr hu
  let a := subLift U.defining g (smoothMap (underlying.map f).unop) s
  let k : X ⟶ ordinary.obj (subdomain U g) := InducedCategory.homMk (Quiver.Hom.op
    (show code (subdomain U g) ⟶ X.algebra from a))
  have hk : k ≫ ordinary.map (subInclusion U g) = f := by
    apply InducedCategory.homEquiv.injective
    apply Quiver.Hom.unop_inj
    change a.comp (Localization.pullback (subInclusion U g)) = _
    rw [nested_pullback]
    exact subLift_base _ _ _ _
  refine ⟨k,⟨hk,cancel_open g _ _ ?_⟩,fun y hy => cancel_open g y k (hy.1.trans hk.symm)⟩
  rw [Category.assoc,hk]
  exact h.symm

/-- A branch specified by an isomorphism of principal opens. Only the
reduced map has to land in the source open. Other sheets may exist. -/
theorem lift_branch (q : freeAlgebra V.dimension) (p : U ⟶ V)
    (e : subdomain U g ≅ subdomain V q)
    (he : subInclusion U g ≫ p = e.hom ≫ subInclusion V q)
    (f : X ⟶ ordinary.obj V)
    (b : ordinary.obj X.base ⟶ ordinary.obj (subdomain U g))
    (h : b ≫ ordinary.map (subInclusion U g) ≫ ordinary.map p = adj.counit.app X ≫ f) :
    ∃! k : X ⟶ ordinary.obj U, k ≫ ordinary.map p = f ∧
      adj.counit.app X ≫ k = b ≫ ordinary.map (subInclusion U g) := by
  have hs : ordinary.map (subInclusion U g) ≫ ordinary.map p =
      ordinary.map e.hom ≫ ordinary.map (subInclusion V q) := by
    rw [← ordinary.map_comp,he,ordinary.map_comp]
  have hb : (b ≫ ordinary.map e.hom) ≫ ordinary.map (subInclusion V q) =
      adj.counit.app X ≫ f := by
    rw [Category.assoc,← hs]
    exact h
  obtain ⟨a,⟨ha,ra⟩,_⟩ := lift_open q f _ hb
  have hi : ordinary.map e.inv ≫ ordinary.map e.hom = 𝟙 _ := by
    rw [← ordinary.map_comp,e.inv_hom_id,ordinary.map_id]
  have hj : ordinary.map e.hom ≫ ordinary.map e.inv = 𝟙 _ := by
    rw [← ordinary.map_comp,e.hom_inv_id,ordinary.map_id]
  refine ⟨a ≫ ordinary.map e.inv ≫ ordinary.map (subInclusion U g),⟨?_,?_⟩,?_⟩
  · rw [Category.assoc,Category.assoc,hs,← Category.assoc (ordinary.map e.inv),hi,
      Category.id_comp,ha]
  · erw [← Category.assoc,ra,Category.assoc,← Category.assoc (ordinary.map e.hom),hj,
      Category.id_comp]
    rfl
  · rintro y ⟨hy,ry⟩
    obtain ⟨z,⟨hz,_⟩,_⟩ := lift_open g y b ry.symm
    have l : z ≫ ordinary.map e.hom = a := by
      apply cancel_open q
      rw [Category.assoc,← hs,← Category.assoc,hz,hy,ha]
    rw [← l,Category.assoc,← Category.assoc (ordinary.map e.hom),hj,Category.id_comp,hz]

/-- The lift recomputed after an arbitrary change of test chart agrees
with restriction of the original lift, for the same reduced branch. -/
theorem restrict_branch {Y : Formal} (r : Y ⟶ X)
    (q : freeAlgebra V.dimension) (p : U ⟶ V)
    (e : subdomain U g ≅ subdomain V q)
    (he : subInclusion U g ≫ p = e.hom ≫ subInclusion V q)
    (k : X ⟶ ordinary.obj U) (b : ordinary.obj X.base ⟶ ordinary.obj (subdomain U g))
    (hk : adj.counit.app X ≫ k = b ≫ ordinary.map (subInclusion U g))
    (l : Y ⟶ ordinary.obj U)
    (hl : adj.counit.app Y ≫ l = ordinary.map (reduction.map r) ≫ b ≫
      ordinary.map (subInclusion U g))
    (hp : l ≫ ordinary.map p = r ≫ k ≫ ordinary.map p) :
    l = r ≫ k := by
  have hr : adj.counit.app Y ≫ r ≫ k =
      ordinary.map (reduction.map r) ≫ b ≫ ordinary.map (subInclusion U g) := by
    erw [← Category.assoc,← adj.counit.naturality r,Category.assoc]
    exact congrArg (fun t => ordinary.map (reduction.map r) ≫ t) hk
  have h : (ordinary.map (reduction.map r) ≫ b) ≫ ordinary.map (subInclusion U g) ≫
      ordinary.map p = adj.counit.app Y ≫ r ≫ k ≫ ordinary.map p := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun t => ordinary.map (reduction.map r) ≫ t) (Category.assoc b _ _).symm).trans ?_
    erw [← Category.assoc _ _ (ordinary.map p),← hr,Category.assoc,Category.assoc]
  apply (lift_branch g q p e he _ _ h).unique
  · exact ⟨hp,hl.trans (Category.assoc _ _ _).symm⟩
  · exact ⟨Category.assoc _ _ _,hr.trans (Category.assoc _ _ _).symm⟩

end SquareKit.FormalOpen

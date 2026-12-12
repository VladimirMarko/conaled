import SquareKit.Internal.Cubical.SmoothConstantCube

/-! Ordinary sheaf amalgamation supplies the patch for a cube-constant sheaf. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y Z : Siteᵒᵖ} {I J : Cubeᵒᵖ} {S : Sieve X.unop} {A : Base.{u}}
    (d : Descent (embed.obj A) S I) {f : X ⟶ Y} (hf : S f.unop) (g : Y ⟶ Z)

abbrev value (d : Descent (embed.obj A) S I) (hf : S f.unop) :=
  d.get (𝟙 I) f hf (.last (Cube.endpoint _ true)) rfl

theorem compatible_step :
    value d (f := f ≫ g) (S.downward_closed hf g.unop) = A.map g (value d hf) := by
  have one := fixed (I := I) (T := A.obj Z) (fun k r =>
    d.get k f hf (.step r g (.last (Cube.endpoint _ true))) (Or.inr rfl)) (by
      intro J K k l r
      have e := d.natural k l f hf (.step r g (.last (Cube.endpoint _ true))) (Or.inr rfl)
      simpa only [Chain.subst, Cube.comp_endpoint] using! e)
  have two := fixed (I := I) (T := A.obj Z) (fun k r =>
    d.get k f hf (.step (Cube.endpoint _ true) g (.last r)) (Or.inl rfl)) (by
      intro J K k l r
      have e := d.natural k l f hf (.step (Cube.endpoint _ true) g (.last r)) (Or.inl rfl)
      simpa only [Chain.subst, Cube.comp_endpoint] using! e)
  have a := d.omit_zero (𝟙 I) f hf (c := .step (Cube.endpoint _ false) g (.last (Cube.endpoint _ true)))
    (d := .last (Cube.endpoint _ true)) (Or.inr rfl) (by rfl) (.first g _)
  have b := d.omit_zero (𝟙 I) f hf (c := .step (Cube.endpoint _ true) g (.last (Cube.endpoint _ false)))
    (d := .last (Cube.endpoint _ true)) (Or.inl rfl) (by rfl) (.final _ g)
  simp only [(embed.obj A).map_id, NatTrans.id_app, types_id_apply, Category.comp_id] at a b
  exact a.symm.trans ((one _ (Cube.endpoint _ true)).trans ((two _ _).trans b))

def matching : Presieve.FamilyOfElements A S.arrows :=
  fun _ f hf => value d (f := f.op) hf

theorem compatible : (matching d).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).mpr
  intro Y Z f g hf
  exact compatible_step d (f := f.op) hf g.op

variable (h : Presieve.IsSheaf SmoothOpenSite.topology A) (hs : S ∈ SmoothOpenSite.topology X.unop)

def glue (h : Presieve.IsSheaf SmoothOpenSite.topology A) (hs : S ∈ SmoothOpenSite.topology X.unop) :=
  (h S hs).amalgamate (matching d) (compatible d)

theorem glue_value : A.map f (glue d h hs) = value d hf :=
  (h S hs).isAmalgamation (compatible d) f.unop hf

theorem glue_unit (z : Value (embed.obj A) X I) :
    z = glue (Descent.unit S z) h hs := by
  apply (h S hs).isSeparatedFor.ext
  intro Y g hg
  rw [glue_value _ (f := g.op) hg]
  change _ = A.map (g.op ≫ 𝟙 _) z
  rw [Category.comp_id]

def patch (h : Presieve.IsSheaf SmoothOpenSite.topology A) :
    Patching (Projection.ofMap (toUnit (embed.obj A))) where
  patch hs _ d _ := glue d h hs
  patch_over _ _ _ _ := rfl
  patch_move {X Y I J S} hs w d hd f k := by
    apply (h _ (SmoothOpenSite.topology.pullback_stable f.unop hs)).isSeparatedFor.ext
    intro Z g hg
    change A.map g.op (A.map f (glue d h hs)) = _
    rw [← types_comp_apply, ← A.map_comp, glue_value _ (f := f ≫ g.op) hg, glue_value _ (f := g.op) hg]
    have l := d.natural (𝟙 I) k (f ≫ g.op) hg (.last (Cube.endpoint _ true)) rfl
    simpa only [Chain.subst, Cube.comp_endpoint, Category.id_comp, Category.comp_id, value, Descent.cube,
      Descent.restrict, Descent.along] using! l
  inverse _ _ z _ := z
  inverse_over _ _ _ _ := rfl
  zero _ hs z := glue_unit h hs z
  one _ _ _ := rfl
  inverse_move _ _ _ _ _ _ := rfl

def localPatch (A : Obj) : Patching (Projection.ofMap (toUnit (lift A))) :=
  patch ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)
end SquareKit.Cubical.SmoothModes.ConstantCube

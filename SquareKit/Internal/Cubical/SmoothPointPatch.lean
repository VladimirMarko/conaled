import SquareKit.Internal.Cubical.SmoothDescent

/-! Evaluate the singleton datum at each real point and then at its
identity. This gives a natural retraction of the descent unit, also over
a specified base. A retraction alone does not construct the localization. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite Limits
namespace Descent
universe u
variable {X Y : Siteᵒᵖ}
variable (S : Sieve X.unop)

theorem mem_point (hs : S ∈ SmoothOpenSite.topology X.unop) (p : X ⟶ op point) : S p.unop := point_mem S hs p.unop

/-- The entire cubical tuple, including the empty product. -/
def patch (hs : S ∈ SmoothOpenSite.topology X.unop) (B : Presheaf.Context.{u}) :
    dataAt (pointMode.directImage.obj B) S ⟶ (pointMode.directImage.obj B).obj X :=
  Pi.lift fun p : X ⟶ op point =>
    sample _ S p (mem_point S hs p) ≫ (recoverCodiscrete B).hom

theorem patch_coord (hs : S ∈ SmoothOpenSite.topology X.unop) (B : Presheaf.Context.{u})
    (p : X ⟶ op point) :
    patch S hs B ≫ Pi.π (fun _ : X ⟶ op point => B) p =
      sample _ S p (mem_point S hs p) ≫ (recoverCodiscrete B).hom :=
  Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
theorem eta_patch (hs : S ∈ SmoothOpenSite.topology X.unop) (B : Presheaf.Context.{u}) :
    eta (pointMode.directImage.obj B) S ≫ patch S hs B = 𝟙 _ := by
  apply Pi.hom_ext
  intro p
  rw [Category.assoc, patch_coord, ← Category.assoc, eta_sample, Category.id_comp]
  change Pi.lift (fun g => Pi.π (fun _ : X ⟶ op point => B) (p ≫ g)) ≫
    Pi.π (fun _ : op point ⟶ op point => B) (𝟙 _) = _
  simp

set_option backward.isDefEq.respectTransparency false in
theorem patch_restrict (hs : S ∈ SmoothOpenSite.topology X.unop)
    (B : Presheaf.Context.{u}) (f : X ⟶ Y) :
    patch S hs B ≫ (pointMode.directImage.obj B).map f =
      restrict _ S f ≫ patch (X := Y) (S.pullback f.unop)
        (SmoothOpenSite.topology.pullback_stable f.unop hs) B := by
  apply Pi.hom_ext
  intro q
  have eq : (pointMode.directImage.obj B).map f ≫
      Pi.π (fun _ : Y ⟶ op point => B) q =
      Pi.π (fun _ : X ⟶ op point => B) (f ≫ q) :=
    Pi.lift_comp_π (fun p => Pi.π (fun _ : X ⟶ op point => B) (f ≫ p)) q
  rw [Category.assoc, eq, patch_coord, Category.assoc, patch_coord,
    ← Category.assoc, restrict_sample]

set_option backward.isDefEq.respectTransparency false in
theorem patch_post (hs : S ∈ SmoothOpenSite.topology X.unop)
    {K L : Presheaf.Context.{u}} (α : K ⟶ L) :
    post S (pointMode.directImage.map α) ≫ patch S hs L =
      patch S hs K ≫ (pointMode.directImage.map α).app X := by
  apply Pi.hom_ext
  intro p
  have eq : (pointMode.directImage.map α).app X ≫
      Pi.π (fun _ : X ⟶ op point => L) p =
      Pi.π (fun _ : X ⟶ op point => K) p ≫ α :=
    Pi.lift_comp_π (fun q => Pi.π (fun _ : X ⟶ op point => K) q ≫ α) p
  rw [Category.assoc, patch_coord, ← Category.assoc, sample_post, Category.assoc,
    Category.assoc (patch S hs K), eq, ← Category.assoc (patch S hs K), patch_coord,
    Category.assoc]
  exact congrArg (fun t => sample _ S p (mem_point S hs p) ≫ t)
    (pointMode.adjunction.counit.naturality α)

section Relative
variable (hs : S ∈ SmoothOpenSite.topology X.unop)
  {K L Δ : Presheaf.Context.{u}} (π : K ⟶ L)
  (a : Δ ⟶ (pointMode.directImage.obj L).obj X)
theorem patch_over (d : Δ ⟶ dataAt (pointMode.directImage.obj K) S)
    (e : d ≫ post S (pointMode.directImage.map π) =
      a ≫ eta (pointMode.directImage.obj L) S) :
    (d ≫ patch S hs K) ≫ (pointMode.directImage.map π).app X = a := by
  rw [Category.assoc, ← patch_post, ← Category.assoc, e, Category.assoc,
    eta_patch, Category.comp_id]

def liftOver (S : Sieve X.unop)
    (z : {f : Δ ⟶ (pointMode.directImage.obj K).obj X //
      f ≫ (pointMode.directImage.map π).app X = a}) :
    {d : Δ ⟶ dataAt (pointMode.directImage.obj K) S //
      d ≫ post S (pointMode.directImage.map π) =
        a ≫ eta (pointMode.directImage.obj L) S} :=
  ⟨z.val ≫ eta _ S, by rw [Category.assoc, eta_post, ← Category.assoc, z.property]⟩

/-- Glue over an arbitrary cubical parameter into the base product. -/
def patchOver
    (z : {d : Δ ⟶ dataAt (pointMode.directImage.obj K) S //
      d ≫ post S (pointMode.directImage.map π) =
        a ≫ eta (pointMode.directImage.obj L) S}) :
    {f : Δ ⟶ (pointMode.directImage.obj K).obj X //
      f ≫ (pointMode.directImage.map π).app X = a} :=
  ⟨z.val ≫ patch S hs K, patch_over S hs π a z.val z.property⟩

theorem leftInverse_patchOver_liftOver :
    Function.LeftInverse (patchOver S hs π a) (liftOver π a S) := by
  intro z
  apply Subtype.ext
  change (z.val ≫ eta _ S) ≫ patch S hs K = _
  rw [Category.assoc, eta_patch, Category.comp_id]

end Relative

end Descent
end SquareKit.Cubical.SmoothModes

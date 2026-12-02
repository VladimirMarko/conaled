import SquareKit.Internal.Cubical.SmallFamilyClassification
import SquareKit.Internal.Cubical.Filling
import SquareKit.Internal.Cubical.DependentFaces
import SquareKit.Internal.Cubical.PartialRestriction
/-! The original face classifier has uniform filling by dependent cofibration extension. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf
open CategoryTheory
universe u
namespace FaceClassifier

def family (Γ : Context.{u}) : Family Γ where
  obj x := faceContext.obj x.obj
  map f := faceContext.map f.hom
  map_id x := faceContext.map_id x.obj
  map_comp f g := faceContext.map_comp f.hom g.hom

def toCof {Γ : Context.{u}} (t : Term (family Γ)) : Cofibration Γ where
  app I := TypeCat.ofHom (fun x => t.val (Γ.elementsMk I x))
  naturality I J f := by
    apply ConcreteCategory.hom_ext
    intro x
    let q : Γ.elementsMk I x ⟶ Γ.elementsMk J (Γ.map f x) := Functor.Elements.homMk f rfl
    exact (t.property q).symm

def ofCof {Γ : Context.{u}} (φ : Cofibration Γ) : Term (family Γ) where
  val x := φ.app x.obj x.val
  property {x y} f := by
    exact (φ.naturality_apply f.hom x.val).symm.trans (congrArg (φ.app y.obj) f.map_val)

def extend {Γ : Context.{u}} {φ : Cofibration Γ} (a : PartialSection (family Γ) φ) : Term (family Γ) :=
  ofCof (φ.dependent (toCof a.toRestricted))

theorem extend_full {Γ : Context.{u}} {φ : Cofibration Γ} (a : PartialSection (family Γ) φ)
    (x : Γ.Elements) (h : φ.Full x) : (extend a).val x = a.val x h := by
  exact congrArg (fun ψ : Cofibration (restrictContext φ) => ψ.app x.obj ⟨x.val,h⟩)
    (φ.dependent_restrict (toCof a.toRestricted))

theorem extend_reindex {Γ Δ : Context.{u}} {φ : Cofibration Γ} (a : PartialSection (family Γ) φ)
    (σ : Δ ⟶ Γ) : extend (a.reindex σ) = (extend a).reindex σ := by
  apply Term.ext
  intro x
  exact congrArg (fun ψ : Cofibration Δ => ψ.app x.obj x.val)
    (φ.dependent_reindex (toCof a.toRestricted) σ).symm

def capFace (Γ : Context.{u}) : Cofibration (total (interval Γ)) :=
  Cofibration.endpoint (generic (interval Γ)) false

def cap {Γ : Context.{u}} {φ : Cofibration Γ} (b : OpenBox (family (total (interval Γ))) φ) :
    PartialSection (family (total (interval Γ))) (capFace Γ) :=
  PartialSection.ofTerm _ (b.base.reindex (projection (interval Γ)))

theorem cap_compatible {Γ : Context.{u}} {φ : Cofibration Γ}
    (b : OpenBox (family (total (interval Γ))) φ) : (cap b).Compatible b.tube := by
  intro x hx hφ
  have he := (Cofibration.full_endpoint (generic (interval Γ)) false x).mp hx
  have ex : (endpointSub Γ false).mapElements.obj ((projection (interval Γ)).mapElements.obj x) = x := by
    rcases x with @⟨I,⟨γ,r⟩⟩
    change r = ULift.up (Cube.endpoint I.unop false) at he
    change (total (interval Γ)).elementsMk I ⟨γ,ULift.up (Cube.endpoint I.unop false)⟩ = (total (interval Γ)).elementsMk I ⟨γ,r⟩
    exact congrArg ((total (interval Γ)).elementsMk I) (Sigma.ext rfl (heq_of_eq he.symm))
  exact (b.boundary ((projection (interval Γ)).mapElements.obj x) hφ).symm.trans
    (eq_of_heq (b.tube.val_heq ex hφ hφ))

noncomputable def boxPartial {Γ : Context.{u}} {φ : Cofibration Γ}
    (b : OpenBox (family (total (interval Γ))) φ) := (cap b).glue b.tube (cap_compatible b)

noncomputable def filling (Γ : Context.{u}) : Filling (family Γ) where
  fill _ _ b := extend (boxPartial b)

theorem filling_lawful (Γ : Context.{u}) : (filling Γ).Lawful where
  fills p φ b := by
    constructor
    · apply Term.ext
      intro x
      let y := (endpointSub _ false).mapElements.obj x
      have hc : (capFace _).Full y := (Cofibration.full_endpoint _ _ _).mpr rfl
      have hj := (Cofibration.full_join (capFace _) (φ.reindex (projection (interval _))) y).mpr (Or.inl hc)
      exact (extend_full (boxPartial b) y hj).trans (glueValue_left (cap b) b.tube y hj hc)
    · intro x hx
      have hj := (Cofibration.full_join (capFace _) (φ.reindex (projection (interval _))) x).mpr (Or.inr hx)
      exact (extend_full (boxPartial b) x hj).trans (glueValue_right (cap b) b.tube (cap_compatible b) x hj hx)
  uniform p φ b σ := by
    exact extend_reindex (boxPartial b) (liftSub (interval _) σ)

noncomputable def native (Γ : Context.{u}) : LawfulFamily Γ :=
  ⟨⟨family Γ, filling Γ⟩, filling_lawful Γ⟩

noncomputable def localFamily (Γ : Context.{u}) : LocalFamily Γ := LocalFamily.ofNative (native Γ)

noncomputable def code (Γ : Context.{u}) : raisedContext Γ ⟶ smallFamilyCodes.{u} :=
  (localFamily Γ).code

noncomputable def decodedIso (Γ : Context.{u}) : decode (code Γ) ≅ family Γ :=
  (localFamily Γ).decodeCodeIso

example : (filling terminal.{u}).Lawful := filling_lawful _

example {Γ Δ : Context.{u}} (σ : Δ ⟶ Γ) : reindex (family Γ) σ = family Δ := rfl

example (Γ : Context.{u}) (x : Γ.Elements) :
    (family Γ).obj x = ULift.{u} (Face.Carrier x.obj.unop.dimension) := rfl

end FaceClassifier
end SquareKit.Cubical.Presheaf

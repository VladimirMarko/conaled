import Applications.Geometry.BandLineDescent
import Applications.Matroid.CoefficientRing

/-! Ring-valued scalar sheaves for the existing unit-cocycle descent construction. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory TopologicalSpace Opposite Applications.Matroid.Coefficients
universe u

namespace RingLine
open UniversalRing

def toBand : CommRingCat.{u} ⥤ BandCat.{u} where
  obj R := BandCat.of R
  map f := Hom.ofRingHom f.hom

def extend : BandCat.{u} ⥤ CommRingCat.{u} where
  obj B := CommRingCat.of (Extension B)
  map f := CommRingCat.ofHom (UniversalRing.map f)
  map_id B := CommRingCat.hom_ext (map_id (B := B))
  map_comp f g := CommRingCat.hom_ext (UniversalRing.map_comp g f)

/-- Nullity on a ring is detected by a finite sum. Its band functor is right adjoint. -/
def adjunction : extend.{u} ⊣ toBand.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun B R => by
      change ((CommRingCat.of (Extension B)) ⟶ R) ≃ Hom B R
      exact
      { toFun := fun f => homEquiv f.hom
        invFun := fun f => CommRingCat.ofHom (lift f)
        left_inv := fun f => CommRingCat.hom_ext (homEquiv.left_inv f.hom)
        right_inv := homEquiv.right_inv }
    homEquiv_naturality_left_symm := fun {B C R} f g => by
      apply CommRingCat.hom_ext; exact (lift_comp (R := R) f g)
    homEquiv_naturality_right := fun f g => by rfl }

variable {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)

def scalars : TopCat.Sheaf BandCat.{u} X where
  obj := O.1 ⋙ toBand
  property := by
    let := adjunction.isRightAdjoint
    apply (TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mpr
    intro ι U
    exact ⟨Limits.isLimitOfPreserves toBand
      ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections O.1).mp O.2 U).some⟩

variable {O} {ι : Type u} {U : ι → Opens X}
  (d : BandLine.Cocycle (scalars O) U)

abbrev res {V W : Opens X} (h : V ≤ W) := (O.1.map (homOfLE h).op).hom

/-- Additive structure on the same compatible families used in scalar descent. -/
def families (W : Opens X) : AddSubgroup (∀ i, O.1.obj (op (W ⊓ U i))) where
  carrier := {s | ∀ i j (V : Opens X) (h : V ≤ W) (hi : V ≤ U i) (hj : V ≤ U j),
    res (O := O) (le_inf h hi) (s i) =
      (show O.1.obj (op V) from (d.transition i j V hi hj).val) * res (O := O) (le_inf h hj) (s j)}
  zero_mem' := (d.zero W).property
  add_mem' := by
    intro a b ha hb i j V h hi hj
    simp only [Pi.add_apply, map_add, ha i j V h hi hj, hb i j V h hi hj]
    exact (mul_add _ _ _).symm
  neg_mem' := by
    intro a ha i j V h hi hj
    simp only [Pi.neg_apply, map_neg, ha i j V h hi hj]
    exact (mul_neg _ _).symm

def Sections (W : Opens X) := ↥(families d W)

instance (W : Opens X) : AddCommGroup (Sections d W) :=
  inferInstanceAs (AddCommGroup ↥(families d W))

instance (W : Opens X) : Module (O.1.obj (op W)) (Sections d W) where
  smul := d.smul W
  one_smul s := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    change res (O := O) (inf_le_left (b := U i) (a := W)) 1 * _ = _
    rw [map_one, one_mul]
  mul_smul a b s := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    change res (O := O) (inf_le_left (b := U i) (a := W)) (a * b) * _ = _
    rw [map_mul, mul_assoc]; rfl
  smul_zero a := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    exact mul_zero _
  smul_add a b c := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    exact mul_add (res (O := O) (inf_le_left (b := U i) (a := W)) a) _ _
  add_smul a b s := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    change res (O := O) (inf_le_left (b := U i) (a := W)) (a + b) * _ = _
    rw [map_add, add_mul]; rfl
  zero_smul s := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    change res (O := O) (inf_le_left (b := U i) (a := W)) 0 * _ = _
    rw [map_zero, zero_mul]; rfl

/-- The scalar-line sheaf has additive, semilinear restriction. -/
def restriction {V W : Opens X} (h : V ≤ W) :
    Sections d W →ₛₗ[res (O := O) h] Sections d V where
  toFun := d.restrict h
  map_add' a b := by
    apply BandLine.Cocycle.carrier_ext
    intro i
    exact map_add (res (O := O) (inf_le_inf h (le_refl (U i)))) _ _
  map_smul' a b := d.action.restrict_smul (homOfLE h) a b

/-- Each native scalar frame is a linear trivialization. -/
def frame (i : ι) (V : Opens X) (h : V ≤ U i) :
    O.1.obj (op V) ≃ₗ[O.1.obj (op V)] Sections d V where
  toEquiv := (d.frame i).equiv V h
  map_add' a b := by
    apply BandLine.Cocycle.carrier_ext
    intro j
    let t : O.1.obj (op (V ⊓ U j)) :=
      (d.transition j i _ inf_le_right (inf_le_left.trans h)).val
    let r := res (O := O) (inf_le_left (a := V) (b := U j))
    exact (congrArg (t * ·) (map_add r a b)).trans (mul_add t _ _)
  map_smul' a b := (d.frame i).map_smul V h a b

end RingLine

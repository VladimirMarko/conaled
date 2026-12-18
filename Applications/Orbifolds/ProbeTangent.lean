import SquareKit.ProbeComposition
import SquareKit.WeilTensor
import Applications.Orbifolds.MixedQuotient

/-! Smooth tensor probes, with tangent structure on the scalar chart. -/
noncomputable section
namespace Orbifolds.ProbeTangent
open CategoryTheory Opposite SquareKit SmoothGeometricKL SmoothPresentationSite
open SheafRelation SheafFunction SmoothAlgebra SmoothOpenSite
attribute [local instance] DualExtension.smoothStructure

abbrev rep (A : Code) := representable (J := SmoothOpenSite.topology) A

/-- The tensor here is the coproduct of presented smooth algebras. -/
def tensor (A B : Code) : product (rep A) (rep B) ≅ rep (SumCode.sum A B) where
  hom := ⟨{
    app T := ↾fun z => Quiver.Hom.op (X := SumCode.sum A B) (Y := T.unop.unop)
      (SumCode.copair (smoothMap z.1.unop) (smoothMap z.2.unop))
    naturality T U g := by
      ext p
      apply Quiver.Hom.unop_inj
      symm
      apply SumCode.unique
      · exact congrArg (Hom.comp (smoothMap g.unop.unop)) (SumCode.copair_left _ _)
      · exact congrArg (Hom.comp (smoothMap g.unop.unop)) (SumCode.copair_right _ _) }⟩
  inv := SheafRelation.lift (representableMap (A := A) (SumCode.inl A B))
    (representableMap (A := B) (SumCode.inr A B))
  hom_inv_id := by
    ext T z
    exact Prod.ext (congrArg Quiver.Hom.op (SumCode.copair_left _ _))
      (congrArg Quiver.Hom.op (SumCode.copair_right _ _))
  inv_hom_id := by
    ext T z
    apply Quiver.Hom.unop_inj
    exact (SumCode.unique _ _ (smoothMap z.unop) rfl rfl).symm


open ProbeComposition
variable {F X : Sheaf SmoothOpenSite.topology Type}

/-- One probe at the smooth tensor presentation. -/
def combine (A B : Code) :
    (X ⟶ exponential (rep B) (exponential (rep A) F)) ≃
      (X ⟶ exponential (rep (SumCode.sum A B)) F) :=
  (pair _ _ _ _).trans {
    toFun h := curry (change (tensor A B).inv X ≫ uncurry h)
    invFun h := curry (change (tensor A B).hom X ≫ uncurry h)
    left_inv h := by
      have e : change (tensor A B).hom X ≫ change (tensor A B).inv X = 𝟙 _ := by
        change change ((tensor A B).hom ≫ (tensor A B).inv) X = _
        rw [Iso.hom_inv_id]
        rfl
      dsimp only
      rw [beta,← Category.assoc,e,Category.id_comp,eta]
    right_inv h := by
      have e : change (tensor A B).inv X ≫ change (tensor A B).hom X = 𝟙 _ := by
        change change ((tensor A B).inv ≫ (tensor A B).hom) X = _
        rw [Iso.inv_hom_id]
        rfl
      dsimp only
      rw [beta,← Category.assoc,e,Category.id_comp,eta] }

theorem combine_parameter (A B : Code) {Y : Sheaf SmoothOpenSite.topology Type}
    (f : Y ⟶ X) (h : X ⟶ exponential (rep B) (exponential (rep A) F)) :
    combine A B (f ≫ h) = f ≫ combine A B h := by
  simp only [combine, Equiv.trans_apply, Equiv.coe_fn_mk, ProbeComposition.parameter,
    SquareKit.DiscreteSheaf.uncurry_parameter, ← curry_parameter]
  rfl

variable {R S : Type} [CommRing R] [Algebra ℝ R] [Structure R]
  [CommRing S] [Algebra ℝ S] [Structure S]
open MixedTransport

def flip : Hom (DualNumber (DualNumber R)) (DualNumber (DualNumber R)) :=
  DualExtension.lift (dual DualExtension.inclusion)
    (TrivSqZeroExt.inl DualNumber.eps) (by
      ext <;> simp only [DualNumber.eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
        zero_smul, smul_zero, add_zero, op_smul_eq_mul, mul_zero])

def vertical : Hom (DualNumber R) (DualNumber (DualNumber R)) :=
  DualExtension.lift (DualExtension.inclusion.comp DualExtension.inclusion)
    (TrivSqZeroExt.inr (DualNumber.eps : DualNumber R))
    (TrivSqZeroExt.inr_mul_inr (R := DualNumber R) (DualNumber.eps : DualNumber R) DualNumber.eps)

theorem flip_apply (z : DualNumber (DualNumber R)) :
    flip z = ⟨⟨z.fst.fst,z.snd.fst⟩,⟨z.fst.snd,z.snd.snd⟩⟩ := by
  change MixedTransport.dual DualExtension.inclusion z.fst +
    MixedTransport.dual DualExtension.inclusion z.snd * TrivSqZeroExt.inl DualNumber.eps = _
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, smul_eq_mul, op_smul_eq_mul] <;>
    simp [MixedTransport.dual,DualExtension.inclusion,DualNumber.eps,
      TrivSqZeroExt.inl,TrivSqZeroExt.inr,TrivSqZeroExt.fst,TrivSqZeroExt.snd,
      show (0 : DualNumber R).1 = 0 from rfl, show (0 : DualNumber R).2 = 0 from rfl]

theorem vertical_apply (z : DualNumber R) :
    vertical z = ⟨⟨z.fst,0⟩,⟨0,z.snd⟩⟩ := by
  let k : Hom R (DualNumber (DualNumber R)) := DualExtension.inclusion.comp DualExtension.inclusion
  change k z.fst + k z.snd * TrivSqZeroExt.inr (DualNumber.eps : DualNumber R) = _
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, smul_eq_mul, op_smul_eq_mul] <;>
    simp [k,Hom.comp,DualExtension.inclusion,DualNumber.eps,
      TrivSqZeroExt.inl,TrivSqZeroExt.inr,TrivSqZeroExt.fst,TrivSqZeroExt.snd,
      show (0 : DualNumber R).1 = 0 from rfl, show (0 : DualNumber R).2 = 0 from rfl]

theorem involution (z : DualNumber (DualNumber R)) : flip (flip z) = z := by
  rw [flip_apply,flip_apply]
  rfl

theorem fixed (z : DualNumber R) : flip (vertical z) = vertical z := by
  rw [flip_apply,vertical_apply]
  rfl

theorem natural_flip (f : Hom R S) (z : DualNumber (DualNumber R)) :
    MixedTransport.dual (MixedTransport.dual f) (flip z) =
      flip (MixedTransport.dual (MixedTransport.dual f) z) := by
  rw [flip_apply,flip_apply]
  rfl

theorem natural_lift (f : Hom R S) (z : DualNumber R) :
    MixedTransport.dual (MixedTransport.dual f) (vertical z) =
      vertical (MixedTransport.dual f z) := by
  rw [vertical_apply,vertical_apply]
  have h : f 0 = 0 := map_zero f.toAlgHom
  simp only [MixedTransport.dual,TrivSqZeroExt.fst,TrivSqZeroExt.snd,h]
  rfl

theorem braid (z : DualNumber (DualNumber (DualNumber R))) :
    flip (MixedTransport.dual flip (flip z)) =
      MixedTransport.dual flip (flip (MixedTransport.dual flip z)) := by
  have m (x : DualNumber (DualNumber (DualNumber R))) :
      MixedTransport.dual flip x = ⟨flip x.fst,flip x.snd⟩ := rfl
  repeat first | erw [m] | erw [flip_apply]
  rfl

/-- Work in one fibre of the projection, so addition keeps its base. -/
def velocity (x : R) : R ≃ {z : DualNumber R // z.fst = x} where
  toFun v := ⟨⟨x,v⟩,rfl⟩
  invFun z := z.val.snd
  left_inv _ := rfl
  right_inv z := Subtype.ext (TrivSqZeroExt.ext z.property.symm rfl)

theorem zero_fibre (x : R) :
    (velocity x 0).val = DualExtension.inclusion x := rfl

theorem projection (f : Operation n) (z : Fin n → DualNumber R) :
    (DualExtension.operation f z).fst = act f (fun i => (z i).fst) := rfl

theorem additive (f : Operation n) (x v w : Fin n → R) :
    (DualExtension.operation f (fun i => (velocity (x i) (v i + w i)).val)).snd =
      (DualExtension.operation f (fun i => (velocity (x i) (v i)).val)).snd +
      (DualExtension.operation f (fun i => (velocity (x i) (w i)).val)).snd := by
  change differential f x (fun i => v i + w i) = differential f x v + differential f x w
  simp only [differential, mul_add, Finset.sum_add_distrib]

open SheafActionQuotient
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
variable {G : Type} [Group G] (a : MixedTransport.Action G n)

/-- Change brackets on the parameter itself, retaining quotient arrows. -/
def grouped (X : Sheaf SmoothOpenSite.topology Type) :
    Object a.representation.action X ≌ Object a.original.action (product (product D D) X) :=
  (a.quotientEquivalence X).trans
    (CategoryTheory.Equivalence.mk (restriction (nest D D X).hom)
      (restriction (nest D D X).inv)
      (eqToIso (by rw [restriction_comp, Iso.inv_hom_id, restriction_id]))
      (eqToIso (by rw [restriction_comp, Iso.hom_inv_id, restriction_id])))

theorem grouped_parameter {Y : Sheaf SmoothOpenSite.topology Type} (f : Y ⟶ X) :
    restriction f ⋙ (grouped a Y).functor =
      (grouped a X).functor ⋙ restriction (parameterMap (product D D) f) := rfl

open TensorProduct
def attach : R ⊗[ℝ] DualNumber ℝ →ₐ[ℝ] DualNumber R :=
  Algebra.TensorProduct.lift DualExtension.inclusion.toAlgHom
    DualExtension.rightInclusion.toAlgHom (fun _ _ => Commute.all _ _)

def detach (z : DualNumber R) : R ⊗[ℝ] DualNumber ℝ :=
  z.fst ⊗ₜ[ℝ] 1 + z.snd ⊗ₜ[ℝ] DualNumber.eps

theorem base (x : R) : attach (x ⊗ₜ[ℝ] 1) = TrivSqZeroExt.inl x := by
  rw [attach,Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem epsilon (x : R) : attach (x ⊗ₜ[ℝ] DualNumber.eps) = TrivSqZeroExt.inr x := by
  rw [attach,Algebra.TensorProduct.lift_tmul]
  change TrivSqZeroExt.inl x * DualExtension.rightInclusion DualNumber.eps = _
  rw [DualExtension.rightInclusion,DualExtension.lift_eps]
  apply TrivSqZeroExt.ext <;> simp only [DualNumber.eps,TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr,mul_zero, smul_eq_mul,op_smul_eq_mul,mul_one,add_zero]

theorem restore (z : DualNumber R) : attach (detach z) = z := by
  rw [detach,map_add,base,epsilon]
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq z

theorem recover (t : R ⊗[ℝ] DualNumber ℝ) : detach (attach t) = t := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    refine Eq.trans ?_ (congrArg₂ (· + ·) ht hu)
    simp only [map_add,detach,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,add_tmul]
    abel
  | tmul x z =>
    have h : z = z.fst • (1 : DualNumber ℝ) + z.snd • DualNumber.eps := by
      apply TrivSqZeroExt.ext <;> simp only [DualNumber.eps,TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_smul,TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.fst_one,TrivSqZeroExt.snd_one,TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
    rw [h,tmul_add,← smul_tmul,← smul_tmul,map_add,base,epsilon]
    simp [detach]

def dualTensor (R : Type) [CommRing R] [Algebra ℝ R] [Structure R] :
    R ⊗[ℝ] DualNumber ℝ ≃ₐ[ℝ] DualNumber R :=
  AlgEquiv.ofBijective attach (Function.bijective_iff_has_inverse.mpr ⟨detach,recover,restore⟩)
end Orbifolds.ProbeTangent

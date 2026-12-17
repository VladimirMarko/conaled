import Applications.Geometry.OrderedAffinePoints
import Applications.Matroid.Krasner

/-! # Krasner points with fixed and varying labelled ground -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory
namespace Applications.Matroid.PluckerBand
open Coefficients KrasnerRecovery
variable {E F : Type} [Finite E] {r : ℕ}

/-- With label type E fixed, every label belongs to the ground, including loops. -/
def krasnerPointEquiv : (BandScheme.affine Krasner ⟶ geometry E r) ≃
    {M : _root_.Matroid E // M.E = Set.univ ∧ M.eRank.toNat = r} :=
  idyllPointEquiv.trans (Equiv.ofBijective
    (fun p : StrongCoefficientMatroid Krasner E r =>
      ⟨p.native,p.native_ground,native_rank p⟩) (by
    constructor
    · exact fun _ _ h => native_injective (congrArg Subtype.val h)
    rintro ⟨M,hE,hr⟩
    have : M.Finite := ⟨Set.toFinite _⟩
    let p := StrongCoefficientMatroid.mk (coordinates M) (coordinates_strong M)
    refine ⟨StrongCoefficientMatroid.castRank hr p,Subtype.ext ?_⟩
    exact (StrongCoefficientMatroid.native_castRank hr p).trans (coordinates_native M hE)))

theorem krasnerPointEquiv_bases (p : Primitive Krasner E r) (I : Set E) :
    (krasnerPointEquiv (affinePointEquiv Krasner E r p.toClass)).val.IsBase I ↔
      ∃ i, Set.range i = I ∧ p.val.val i ≠ 0 :=
  idyllPointEquiv_bases p I

theorem krasnerPointEquiv_support [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
    (g : BandScheme.affine F ⟶ geometry E r) :
    (krasnerPointEquiv (BandScheme.specMap (Krasner.support F) ≫ g)).val =
      (idyllPointEquiv g).native := by
  change (idyllPointEquiv _).native = _
  rw [idyllPointEquiv_naturality,StrongCoefficientMatroid.native_map]

/-- An ambient label outside the finite ground is distinct from a loop. -/
structure LabelledKrasnerPoint (α : Type) where
  ground : Set α
  finite_ground : ground.Finite
  rank : ℕ
  point : letI := finite_ground.to_subtype
          BandScheme.affine Krasner ⟶ geometry ground rank

variable {α : Type}

def labelledPointEquiv : LabelledKrasnerPoint α ≃ LabelledStrongMatroid Krasner α where
  toFun P :=
    let := P.finite_ground.to_subtype
    ⟨P.ground,P.finite_ground,P.rank,idyllPointEquiv P.point⟩
  invFun M := ⟨M.ground,M.finite_ground,M.rank,idyllPointEquiv.symm M.coordinates⟩
  left_inv P := by
    cases P with
    | mk G h r p =>
      let := h.to_subtype
      exact congrArg (LabelledKrasnerPoint.mk G h r) (idyllPointEquiv.symm_apply_apply p)
  right_inv M := by
    exact congrArg (LabelledStrongMatroid.mk M.ground M.finite_ground M.rank)
      (idyllPointEquiv.apply_symm_apply M.coordinates)

def labelledKrasnerEquiv : LabelledKrasnerPoint α ≃ FiniteMatroid α :=
  labelledPointEquiv.trans labelledEquiv

theorem labelledKrasnerEquiv_ground (P : LabelledKrasnerPoint α) :
    (labelledKrasnerEquiv P).val.E = P.ground :=
  (labelledPointEquiv P).native_ground

theorem labelledKrasnerEquiv_native (P : LabelledKrasnerPoint α) :
    letI := P.finite_ground.to_subtype
    (labelledKrasnerEquiv P).val = (krasnerPointEquiv P.point).val.mapEmbedding
      ⟨Subtype.val,Subtype.val_injective⟩ := rfl

end Applications.Matroid.PluckerBand

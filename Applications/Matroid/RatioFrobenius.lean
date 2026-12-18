import Applications.Matroid.FrobeniusReturn
import Applications.Matroid.FieldOfDefinition

/-! # Frobenius periods of labelled rescaling classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.RescalingClasses
open Coefficients IntermediateField Module FiniteField
variable (k : Type*) [Field k] {K E : Type*} [Field K] [Algebra k K] [Finite E]
  {M : _root_.Matroid E} {r : ℕ} (L : BasisListing M r) (a : RescalingClasses M r K)

/-- Relative field of definition, retaining the chosen base. -/
def ratioField : IntermediateField k K :=
  adjoin k ((fun Q => (crossRatio L a Q).val) '' {Q | Q.Nondegenerate})

theorem ratioField_le (S : IntermediateField k K) :
    ratioField k L a ≤ S ↔ ∃! b, map (Hom.ofRingHom S.toSubfield.subtype) b = a := by
  rw [← fieldOfDefinition_le_iff L a,fieldOfDefinition,Subfield.closure_le,ratioField,
    adjoin_le_iff]
  rfl

def ratioDegree := finrank k (ratioField k L a)

variable [Fintype k]

def frobenius : RescalingClasses M r K → RescalingClasses M r K :=
  map (Hom.ofRingHom (frobeniusAlgHom k K).toRingHom)

theorem ratio_iterate (Q : BasisQuadrangle M) (n : ℕ) :
    (crossRatio L ((frobenius k)^[n] a) Q).val =
      (crossRatio L a Q).val ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',frobenius,crossRatio_map]
    change (crossRatio L ((frobenius k)^[n] a) Q).val ^ Fintype.card k = _
    rw [ih,← pow_mul,pow_succ]

variable [Finite K]

theorem labelled_return (n : ℕ) :
    (frobenius k)^[n] a = a ↔ ratioDegree k L a ∣ n := by
  rw [eq_iff_ratios L,ratioDegree,ratioField,FrobeniusReturn.degree_dvd]
  simp only [Units.ext_iff,ratio_iterate,Set.forall_mem_image,Set.mem_ofPred_eq]

theorem first_return : IsLeast {n : ℕ | 0 < n ∧ (frobenius k)^[n] a = a} (ratioDegree k L a) :=
  ⟨⟨finrank_pos,(labelled_return k L a _).mpr dvd_rfl⟩,
    fun _ h => Nat.le_of_dvd h.1 ((labelled_return k L a _).mp h.2)⟩

/-- Any compatible action can be used, including actions with stabilizers. -/
theorem labelled_symmetry {G : Type*} [Group G] [MulAction G (RescalingClasses M r K)]
    (comm : ∀ g : G, ∀ b : RescalingClasses M r K, frobenius k (g • b) = g • frobenius k b)
    {g : G} (ha : frobenius k a = g • a) (n : ℕ) :
    ratioDegree k L a ∣ n ↔ g^n ∈ MulAction.stabilizer G a :=
  (labelled_return k L a n).symm.trans (FrobeniusReturn.return_iff comm ha n)

end Applications.Matroid.RescalingClasses

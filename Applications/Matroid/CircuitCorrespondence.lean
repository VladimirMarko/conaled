import Applications.Matroid.CircuitExpansion
import Applications.Matroid.SignatureTransport

/-! # Projective correspondence using a circuit signature alone -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Function Set FundamentalRows PluckerCoordinates
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] [Fintype E]
  {M : _root_.Matroid E} {X Y : Set (E → F)} {m r s : ℕ}

theorem SignaturePair.expansion_iff (p : SignaturePair M X Y) (hg : M.E = univ) (hm : 3 ≤ m) :
    CircuitExpansion M X m ↔ OrthogonalUpTo X Y m := by
  rw [CircuitExpansion.iff_rows p.circuits hg hm,← FundamentalRows.unique hg p]

theorem PluckerCoordinates.expansion_iff_bounded {p : PluckerCoordinates F E r}
    (a : (Fin r ⊕ Fin s) ≃ E) (hp : p.Weak) (hm : 3 ≤ m) :
    CircuitExpansion (p.native hp) (p.circuitVectors a) m ↔ p.Bounded m := by
  rw [(signaturePair a hp).expansion_iff (p.native_ground hp) hm,bounded_iff_orthogonal a hp]

/-- The support matroid is supplied. The only coefficient data are the
circuits, tested on at most two outside labels. -/
@[ext] structure WeakCircuits (F E : Type*) [CommGroupWithZero F] [NullRelation F]
    [Tract F] [Fintype E] (r : ℕ) where
  matroid : _root_.Matroid E
  circuits : Set (E → F)
  ground : matroid.E = univ
  rank : matroid.eRank.toNat = r
  circuit : IsSignature matroid.IsCircuit circuits
  expansion : CircuitExpansion matroid circuits 3

namespace WeakCircuits

def signatures (p : WeakCircuits F E r) : WeakSignatures F E r :=
  let h := (CircuitExpansion.iff_rows p.circuit p.ground le_rfl).mp p.expansion
  ⟨p.matroid,p.circuits,rows p.matroid p.circuits,p.ground,p.rank,p.circuit,
    signature p.circuit p.ground (fun u hu v hv hn => h u hu v hv (hn.trans (by decide))),h⟩

def forget : WeakSignatures F E r ≃ WeakCircuits F E r where
  toFun p := ⟨p.matroid,p.circuits,p.ground,p.rank,p.circuit,
    (p.pair.expansion_iff p.ground le_rfl).mpr p.orthogonal⟩
  invFun := signatures
  left_inv p := WeakSignatures.ext rfl rfl (FundamentalRows.unique p.ground p.pair).symm
  right_inv _ := rfl

variable (a : (Fin r ⊕ Fin s) ≃ E)

def weak : WeakCoefficientMatroid F E r ≃ WeakCircuits F E r :=
  (WeakSignatures.weak a).trans forget

@[simp] theorem weak_circuits (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (weak a (WeakCoefficientMatroid.mk p hp)).circuits = p.circuitVectors a := rfl

/-- Every circuit is tested at each basis, without an outside-label bound. -/
def Strong (p : WeakCircuits F E r) : Prop := ∀ m, CircuitExpansion p.matroid p.circuits m

theorem strong_iff (S : WeakSignatures F E r) : (forget S).Strong ↔ S.Strong := by
  constructor
  · intro h u hu v hv
    let m := max 3 (support u ∩ support v).ncard
    exact (S.pair.expansion_iff S.ground (le_max_left _ _)).mp (h m) u hu v hv (le_max_right _ _)
  · intro h m
    change CircuitExpansion S.matroid S.circuits m
    apply CircuitExpansion.of_rows S.circuit S.ground
    rw [← FundamentalRows.unique S.ground S.pair]
    exact fun u hu v hv _ => h u hu v hv

def strong : StrongCoefficientMatroid F E r ≃ {p : WeakCircuits F E r // p.Strong} :=
  (WeakSignatures.strong a).trans (forget.subtypeEquiv fun S => (strong_iff S).symm)

theorem strong_val (P : StrongCoefficientMatroid F E r) :
    (strong a P).val = weak a P.toWeak := rfl

end WeakCircuits
end Applications.Matroid

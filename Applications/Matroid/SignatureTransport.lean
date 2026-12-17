import Applications.Matroid.SignatureRecovery

/-! # Projective correspondence with weak and strong signature pairs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Set Function PluckerCoordinates

/-- A full labelled matroid with circuit and cocircuit signatures
orthogonal whenever at most three labels contribute. -/
@[ext] structure WeakSignatures (F E : Type*) [CommGroupWithZero F] [NullRelation F]
    [Tract F] [Fintype E] (r : ℕ) where
  matroid : _root_.Matroid E
  circuits : Set (E → F)
  cocircuits : Set (E → F)
  ground : matroid.E = univ
  rank : matroid.eRank.toNat = r
  circuit : IsSignature matroid.IsCircuit circuits
  cocircuit : IsSignature matroid.IsCocircuit cocircuits
  orthogonal : OrthogonalUpTo circuits cocircuits 3

namespace WeakSignatures
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [Fintype E] {r s : ℕ} (a : (Fin r ⊕ Fin s) ≃ E)

theorem pair (S : WeakSignatures F E r) : SignaturePair S.matroid S.circuits S.cocircuits :=
  ⟨S.circuit,S.cocircuit,fun x hx y hy h => S.orthogonal x hx y hy (h.trans (by decide))⟩

def ofCoordinates (p : PluckerCoordinates F E r) (hp : p.Weak) : WeakSignatures F E r where
  matroid := p.native hp
  circuits := p.circuitVectors a
  cocircuits := p.cocircuitVectors
  ground := p.native_ground hp
  rank := by
    obtain ⟨x,hx⟩ := p.nonzero
    have hB : (p.native hp).IsBase (range x) := ⟨x,rfl,hx⟩
    rw [← hB.encard_eq_eRank,← Set.ncard_def]
    exact PluckerCoordinates.IsBase.ncard ⟨x,rfl,hx⟩
  circuit := (signaturePair a hp).circuits
  cocircuit := (signaturePair a hp).cocircuits
  orthogonal := weak_orthogonal a hp

private theorem eq_iff {p q : PluckerCoordinates F E r} {hp : p.Weak} {hq : q.Weak} :
    ofCoordinates a p hp = ofCoordinates a q hq ↔ p.ScalarEquivalent q := by
  constructor
  · exact fun h => (scalarEquivalent_iff_cocircuitVectors hp hq).mpr (congrArg cocircuits h)
  intro h
  apply WeakSignatures.ext
  · exact native_eq_of_scalarEquivalent hp hq h
  · apply (scalarEquivalent_iff_cocircuitVectors (hp.signedComplement a)
      (hq.signedComplement a)).mp
    obtain ⟨u,rfl⟩ := h
    exact ⟨u,signedComplement_scale _ _ _⟩
  · exact (scalarEquivalent_iff_cocircuitVectors hp hq).mp h

/-- A choice of reference enumeration or unit representative has no
effect on the recovered signatures. -/
def weak : WeakCoefficientMatroid F E r ≃ WeakSignatures F E r :=
  let f : WeakCoefficientMatroid F E r → WeakSignatures F E r :=
    Quotient.lift (fun p => ofCoordinates a p.val p.property) (fun _ _ => (eq_iff a).mpr)
  Equiv.ofBijective f (by
    constructor
    · intro P Q
      induction P using Quotient.inductionOn with
      | _ p =>
        induction Q using Quotient.inductionOn with
        | _ q =>
          exact fun h => WeakCoefficientMatroid.mk_eq_mk.mpr
            ((eq_iff a (hp := p.property) (hq := q.property)).mp h)
    intro S
    obtain ⟨p,hp,hm,hy,hx⟩ := S.pair.recover_weak a S.ground S.rank S.orthogonal
    exact ⟨WeakCoefficientMatroid.mk p hp,WeakSignatures.ext hm hx hy⟩)

@[simp] theorem weak_mk (p : PluckerCoordinates F E r) (hp : p.Weak) :
    weak a (WeakCoefficientMatroid.mk p hp) = ofCoordinates a p hp := rfl

theorem weak_change (d : (Fin r ⊕ Fin s) ≃ E) : weak (F := F) a = weak d := by
  apply Equiv.ext
  intro P
  induction P using Quotient.inductionOn with
  | _ p => exact WeakSignatures.ext rfl (p.val.circuitVectors_change a p.property d) rfl

/-- Strong signatures require orthogonality at every overlap. -/
def Strong (S : WeakSignatures F E r) : Prop :=
  ∀ x ∈ S.circuits, ∀ y ∈ S.cocircuits, NullFamily (fun i => x i * y i)

def strong : StrongCoefficientMatroid F E r ≃ {S : WeakSignatures F E r // S.Strong} :=
  let f : StrongCoefficientMatroid F E r → {S : WeakSignatures F E r // S.Strong} :=
    fun P => ⟨weak a P.toWeak,by
      induction P using Quotient.inductionOn with
      | _ p => exact (strong_iff_orthogonal a p.property.weak).mp p.property⟩
  Equiv.ofBijective f (by
    constructor
    · exact fun _ _ h => StrongCoefficientMatroid.toWeak_injective
        ((weak a).injective (congrArg Subtype.val h))
    rintro ⟨S,hS⟩
    obtain ⟨P,rfl⟩ := (weak a).surjective S
    induction P using Quotient.inductionOn with
    | _ p => exact ⟨StrongCoefficientMatroid.mk p.val
        ((strong_iff_orthogonal a p.property).mpr hS),Subtype.ext rfl⟩)

theorem strong_val (P : StrongCoefficientMatroid F E r) :
    (strong a P).val = weak a P.toWeak := rfl

/-- Coefficient transport includes all unit multiples over the target. -/
theorem map_iff {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (g : Hom F G) (S : WeakSignatures F E r) (T : WeakSignatures G E r) :
    WeakCoefficientMatroid.map g ((weak a).symm S) = (weak a).symm T ↔
      S.matroid = T.matroid ∧
      (∀ z, z ∈ T.circuits ↔ ∃ x ∈ S.circuits, ∃ u : Gˣ, z = fun i => u.val * g (x i)) ∧
      (∀ z, z ∈ T.cocircuits ↔ ∃ x ∈ S.cocircuits, ∃ u : Gˣ, z = fun i => u.val * g (x i)) := by
  obtain ⟨P,rfl⟩ := (weak a).surjective S
  rw [Equiv.symm_apply_apply,Equiv.eq_symm_apply]
  induction P using Quotient.inductionOn with
  | _ p =>
    change ofCoordinates a (p.val.map g) (p.property.map g) = T ↔ _
    have hm := WeakCoefficientMatroid.native_map g (WeakCoefficientMatroid.mk p.val p.property)
    constructor
    · rintro rfl
      exact ⟨hm.symm,circuitVectors_map p.val a g,cocircuitVectors_map p.val g⟩
    rintro ⟨hn,hx,hy⟩
    exact WeakSignatures.ext (hm.trans hn)
      (Set.ext fun z => (circuitVectors_map p.val a g z).trans (hx z).symm)
      (Set.ext fun z => (cocircuitVectors_map p.val g z).trans (hy z).symm)

end WeakSignatures

namespace PluckerCoordinates
variable {F E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} (p : PluckerCoordinates F E r) (e : E ≃ D)

theorem cocircuitVectors_relabel (z : D → F) :
    z ∈ (p.relabel e).cocircuitVectors ↔ z ∘ e ∈ p.cocircuitVectors := by
  constructor
  · rintro ⟨b,hb,i,a,rfl⟩
    refine ⟨e.symm ∘ b,hb,i,a,?_⟩
    funext y
    simp [FieldPlucker.replacementChart,comp_update]
  rintro ⟨b,hb,i,a,ha⟩
  refine ⟨e ∘ b,by simpa [← comp_assoc] using hb,i,a,?_⟩
  funext y
  simpa [FieldPlucker.replacementChart,comp_update,← comp_assoc] using congrFun ha (e.symm y)

theorem circuitVectors_relabel (a : (Fin r ⊕ Fin s) ≃ E) (z : D → F) :
    z ∈ (p.relabel e).circuitVectors (a.trans e) ↔ z ∘ e ∈ p.circuitVectors a := by
  rw [circuitVectors,signedComplement_relabel,cocircuitVectors_relabel]
  rfl

end PluckerCoordinates

namespace WeakSignatures
variable {F E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [Fintype E] [Fintype D] {r s : ℕ} (a : (Fin r ⊕ Fin s) ≃ E)

theorem relabel_iff (e : E ≃ D) (S : WeakSignatures F E r) (T : WeakSignatures F D r) :
    WeakCoefficientMatroid.relabel e ((weak a).symm S) = (weak (a.trans e)).symm T ↔
      S.matroid.mapEquiv e = T.matroid ∧
      (∀ z, z ∈ T.circuits ↔ z ∘ e ∈ S.circuits) ∧
      (∀ z, z ∈ T.cocircuits ↔ z ∘ e ∈ S.cocircuits) := by
  obtain ⟨P,rfl⟩ := (weak a).surjective S
  rw [Equiv.symm_apply_apply,Equiv.eq_symm_apply]
  induction P using Quotient.inductionOn with
  | _ p =>
    change ofCoordinates (a.trans e) (p.val.relabel e) (p.property.relabel e) = T ↔ _
    have hm := p.val.native_relabel e p.property
    constructor
    · rintro rfl
      exact ⟨hm.symm,circuitVectors_relabel p.val e a,cocircuitVectors_relabel p.val e⟩
    rintro ⟨hn,hx,hy⟩
    exact WeakSignatures.ext (hm.trans hn)
      (Set.ext fun z => (circuitVectors_relabel p.val e a z).trans (hx z).symm)
      (Set.ext fun z => (cocircuitVectors_relabel p.val e z).trans (hy z).symm)

end WeakSignatures
end Applications.Matroid

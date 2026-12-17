import Applications.Matroid.SignatureOrthogonality
import Applications.Matroid.BasisGraph

/-! # Ratios from abstract circuit and cocircuit signatures

Only two-label orthogonality is needed to compare the two possible
formulas for an exchange. No Plücker coordinates are assumed.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Function Coefficients
variable {E F : Type*} [CommGroupWithZero F] {M : _root_.Matroid E}
  {A B C K : Set E} {x y z t : E} {X Y : Set (E → F)}

/-- Exactly one full unit orbit for each prescribed support. -/
structure IsSignature (P : Set E → Prop) (X : Set (E → F)) : Prop where
  supports : ∀ C, C ∈ support '' X ↔ P C
  scale : ∀ v ∈ X, ∀ a : Fˣ, (fun i => a.val * v i) ∈ X
  proportional : ∀ v ∈ X, ∀ w ∈ X, support v = support w →
    ∃ a : Fˣ, v = fun i => a.val * w i

/-- A directed exchange with both its removed and inserted label. -/
structure Exchange (M : _root_.Matroid E) (A B : Set E) (x y : E) : Prop where
  source : M.IsBase A
  target : M.IsBase B
  out : x ∈ A
  fresh : y ∉ A
  eq : B = insert y (A \ {x})

namespace Exchange
variable (e : Exchange M A B x y)
include e

theorem ne : x ≠ y := ne_of_mem_of_not_mem e.out e.fresh

theorem adj : (BasisGraph.graph M).Adj A B :=
  ⟨e.source,e.target,x,e.out,y,e.fresh,e.eq⟩

theorem reverse : Exchange M B A y x := by
  obtain ⟨ha,hb,hx,hy,rfl⟩ := e
  exact ⟨hb,ha,mem_insert _ _,by grind,by ext; grind⟩

theorem labels (f : Exchange M A B z t) : x = z ∧ y = t := by
  have := e.reverse.fresh
  have := e.reverse.out
  obtain ⟨_,_,_,_,_⟩ := e
  obtain ⟨_,_,_,_,_⟩ := f
  grind

theorem circuit : M.IsCircuit (M.fundCircuit y A) :=
  e.source.fundCircuit_isCircuit (e.target.subset_ground e.reverse.out) e.fresh

theorem cocircuit : M.IsCocircuit (M.fundCocircuit x A) :=
  _root_.Matroid.fundCocircuit_isCocircuit e.out e.source

theorem mem_circuit : x ∈ M.fundCircuit y A := by
  rw [e.source.indep.mem_fundCircuit_iff (by rw [e.source.closure_eq]
                                             exact e.target.subset_ground e.reverse.out) e.fresh,
    ← insert_sdiff_singleton_comm e.ne.symm, ← e.eq]
  exact e.target.indep

theorem mem_cocircuit : y ∈ M.fundCocircuit x A :=
  e.source.mem_fundCocircuit_iff_mem_fundCircuit.mpr e.mem_circuit

theorem inter : M.fundCircuit y A ∩ M.fundCocircuit x A = {x,y} := by
  have hc := M.fundCircuit_subset_insert y A
  have hk := M.fundCocircuit_subset_insert_compl x A
  have := M.mem_fundCircuit y A
  have := M.mem_fundCocircuit x A
  have := e.mem_circuit
  have := e.mem_cocircuit
  ext; grind

theorem common_union {D : Set E} (f : Exchange M C D z t) (h : insert y A = insert t C) :
    M.fundCircuit y A = M.fundCircuit t C :=
  e.circuit.eq_fundCircuit_of_subset f.source.indep (h ▸ M.fundCircuit_subset_insert y A)

theorem common_tail {D : Set E} (f : Exchange M C D z t) (h : A \ {x} = C \ {z}) :
    M.fundCocircuit x A = M.fundCocircuit z C := by
  apply e.cocircuit.isCircuit.eq_fundCircuit_of_subset f.source.compl_isBase_dual.indep
  have hs := M.fundCocircuit_subset_insert_compl x A
  have hg := e.source.subset_ground
  have := e.out
  intro i hi
  have := Set.ext_iff.mp h i
  grind

end Exchange

namespace IsSignature
variable {P : Set E → Prop}

open Classical in
/-- A representative with prescribed support. The fallback is never
observed when the requested support belongs to the family. -/
def representative (X : Set (E → F)) (C : Set E) : E → F :=
  if h : C ∈ support '' X then h.choose else 0

theorem spec (h : IsSignature P X) (hc : P C) :
    representative X C ∈ X ∧ support (representative X C) = C := by
  have h' := (h.supports C).mpr hc
  rw [representative, dite_eq_left h']
  exact h'.choose_spec

end IsSignature

open IsSignature

/-- Oriented replacement ratio at a fixed tuple position, before reordering. -/
def ratio (M : _root_.Matroid E) (Y : Set (E → F)) (A : Set E) (x y : E) : F :=
  let v := representative Y (M.fundCocircuit x A)
  v y / v x

variable [NullRelation F] [Tract F] [Fintype E]

/-- A single two-term null product determines the exchange ratio. -/
theorem Exchange.ratio_eq (e : Exchange M A B x y) {u v : E → F}
    (hc : support u = M.fundCircuit y A) (hk : support v = M.fundCocircuit x A)
    (hn : NullFamily (fun i => u i * v i)) :
    v y / v x = Tract.epsilon * (u x / u y) := by
  have hi : support u ∩ support v = {x,y} := by rw [hc,hk,e.inter]
  have hx : v x ≠ 0 := by change x ∈ support v; rw [hk]; exact M.mem_fundCocircuit _ _
  have hy : u y ≠ 0 := by change y ∈ support u; rw [hc]; exact M.mem_fundCircuit _ _
  have hz (i : E) (hix : i ≠ x) (hiy : i ≠ y) : u i * v i = 0 := by
    by_contra h
    have hm : i ∈ support u ∩ support v := ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
    rw [hi] at hm
    simp [hix,hiy] at hm
  have h := (Tract.nullFamily_pair_iff _ e.ne hz).mp hn
  rw [← mul_div_assoc, div_eq_div_iff hx hy, mul_comm (v y), h, mul_assoc]

structure SignaturePair (M : _root_.Matroid E) (X Y : Set (E → F)) : Prop where
  circuits : IsSignature M.IsCircuit X
  cocircuits : IsSignature M.IsCocircuit Y
  orthogonal : OrthogonalUpTo X Y 2

namespace SignaturePair
variable (p : SignaturePair M X Y)
include p

theorem ratio_eq (e : Exchange M A B x y) {u v : E → F}
    (hu : u ∈ X) (hv : v ∈ Y) (hc : support u = M.fundCircuit y A)
    (hk : support v = M.fundCocircuit x A) :
    v y / v x = Tract.epsilon * (u x / u y) := by
  apply e.ratio_eq hc hk
  exact p.orthogonal u hu v hv (by rw [hc,hk,e.inter,ncard_pair e.ne])

theorem ratio_circuit (e : Exchange M A B x y) {u : E → F}
    (hu : u ∈ X) (hc : support u = M.fundCircuit y A) :
    ratio M Y A x y = Tract.epsilon * (u x / u y) := by
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  exact p.ratio_eq e hu hv hc hk

theorem ratio_cocircuit (e : Exchange M A B x y) {v : E → F}
    (hv : v ∈ Y) (hk : support v = M.fundCocircuit x A) :
    ratio M Y A x y = v y / v x := by
  obtain ⟨hu,hc⟩ := p.circuits.spec e.circuit
  exact (p.ratio_circuit e hu hc).trans (p.ratio_eq e hu hv hc hk).symm

theorem ratio_ne_zero (e : Exchange M A B x y) : ratio M Y A x y ≠ 0 := by
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  rw [p.ratio_cocircuit e hv hk]
  exact div_ne_zero (show y ∈ support _ from hk.symm ▸ e.mem_cocircuit)
    (show x ∈ support _ from hk.symm ▸ M.mem_fundCocircuit _ _)

end SignaturePair
namespace PluckerCoordinates

variable {r s : ℕ} {q : PluckerCoordinates F E r}

omit [Fintype E] in
private theorem cocircuit_signature [Finite E] (hq : q.Weak) :
    IsSignature (q.native hq).IsCocircuit q.cocircuitVectors where
  supports := cocircuitVectors_support hq
  scale := by
    rintro _ ⟨b,hb,i,a,rfl⟩ u
    exact ⟨b,hb,i,u * a,by simp [mul_assoc]⟩
  proportional _ hx _ hy := cocircuit_proportional hq hx hy

/-- Weak coordinates supply both signatures, with one more label of
orthogonality than required to integrate their ratios. -/
theorem signaturePair (a : (Fin r ⊕ Fin s) ≃ E) (hq : q.Weak) :
    SignaturePair (q.native hq) (q.circuitVectors a) q.cocircuitVectors where
  circuits := by
    have hc := cocircuit_signature (hq.signedComplement a)
    exact ⟨circuitVectors_support q a hq,hc.scale,hc.proportional⟩
  cocircuits := cocircuit_signature hq
  orthogonal x hx y hy h := weak_orthogonal a hq x hx y hy (h.trans (by decide))

end PluckerCoordinates
end Applications.Matroid

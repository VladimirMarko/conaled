import Applications.Matroid.CircuitCorrespondence
import Examples.MatroidSignatureOrthogonality

/-! # The first and all subsequent strict expansion cutoffs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCircuitExpansion
open Applications.Matroid Coefficients Function Set PluckerCoordinates FundamentalRows

/-- Three parallel labels, with each circuit assigned equal entries on its support. -/
def line : Matroid (Fin 3) :=
  (rankOne (fun _ => (1 : ℚ)) ⟨0,one_ne_zero⟩).native (rankOne_strong _ _).weak

open Classical in
def flatSigns : Set (Fin 3 → ℚ) :=
  {v | ∃ C, line.IsCircuit C ∧ ∃ a : ℚˣ, v = fun i => if i ∈ C then a.val else 0}

open Classical in
private theorem flat_support (C : Set (Fin 3)) (a : ℚˣ) :
    support (fun i => if i ∈ C then a.val else 0) = C := by
  ext i
  simp [mem_support,a.ne_zero]

theorem flat_signature : IsSignature line.IsCircuit flatSigns where
  supports C := by
    constructor
    · rintro ⟨_,⟨D,hd,a,rfl⟩,rfl⟩
      rwa [flat_support]
    · exact fun hc => ⟨_,⟨C,hc,1,rfl⟩,flat_support _ _⟩
  scale := by
    rintro _ ⟨C,hc,a,rfl⟩ b
    exact ⟨C,hc,b*a,by funext i; simp [mul_ite]⟩
  proportional := by
    rintro _ ⟨C,hc,a,rfl⟩ _ ⟨D,hd,b,rfl⟩ he
    rw [flat_support,flat_support] at he
    subst D
    refine ⟨a*b⁻¹,?_⟩
    funext i
    simp [mul_ite]

private theorem edge (i j : Fin 3) (h : i ≠ j) : Exchange line {i} {j} i j := by
  have hb (k : Fin 3) : line.IsBase {k} :=
    ⟨fun _ => k,Set.range_const,one_ne_zero⟩
  exact ⟨hb _,hb _,rfl,Ne.symm h,by simp⟩

/-- The common cocircuit would need each pair of entries to be opposite. -/
theorem no_partner (Y : Set (Fin 3 → ℚ)) : ¬ SignaturePair line flatSigns Y := by
  classical
  intro p
  have e := edge 0 1 (by decide)
  obtain ⟨hv,hk⟩ := p.cocircuits.spec e.cocircuit
  let v := IsSignature.representative Y (line.fundCocircuit 0 {0})
  have hn : v 0 ≠ 0 := show 0 ∈ support v from hk.symm ▸ line.mem_fundCocircuit _ _
  have opp (i j : Fin 3) (h : i ≠ j) : v j = -v i := by
    have f := edge i j h
    have hd : support v = line.fundCocircuit i {i} :=
      hk.trans (e.common_tail f (by simp))
    have hi : v i ≠ 0 := show i ∈ support v from hd.symm ▸ line.mem_fundCocircuit _ _
    let u := fun k => if k ∈ line.fundCircuit j {i} then (1 : ℚˣ).val else 0
    have hu : u ∈ flatSigns := ⟨_,f.circuit,1,rfl⟩
    have he := p.ratio_eq f hu hv (flat_support _ _) hd
    change v j / v i = _ at he
    rw [div_eq_iff hi] at he
    simpa [u,f.mem_circuit,line.mem_fundCircuit] using he
  have h₁ := opp 0 1 (by decide)
  have h₂ := opp 1 2 (by decide)
  have h₃ := opp 0 2 (by decide)
  exact hn (by linarith)

theorem first_gap : CircuitExpansion line flatSigns 2 ∧
    ¬ OrthogonalUpTo flatSigns (rows line flatSigns) 2 ∧ ¬ CircuitExpansion line flatSigns 3 := by
  have hg : line.E = univ := rfl
  have hn : ¬ OrthogonalUpTo flatSigns (rows line flatSigns) 2 :=
    fun h => no_partner _ ⟨flat_signature,signature flat_signature hg h,h⟩
  exact ⟨CircuitExpansion.two flat_signature,hn,fun h => hn (fun u hu v hv he =>
    (CircuitExpansion.iff_rows flat_signature hg le_rfl).mp h u hu v hv (he.trans (by decide)))⟩

open MatroidUniformObstruction

theorem sharp_full (m : ℕ) (hm : 3 ≤ m) :
    ∃ (F E : Type) (_ : CommGroupWithZero F) (_ : NullRelation F) (_ : Tract F)
      (_ : Fintype E) (M : Matroid E) (X : Set (E → F)), Nat.card E = 2*m ∧
      M.E = univ ∧ IsSignature M.IsCircuit X ∧ CircuitExpansion M X m ∧ ¬ CircuitExpansion M X (m+1) := by
  obtain ⟨F,E,g,n,t,p,hc,_,hp,hb,hf⟩ := MatroidUniformObstruction.sharp m hm
  have : Finite E := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite E
  let a : (Fin m ⊕ Fin m) ≃ E := Fintype.equivOfCardEq (by
    rw [Nat.card_eq_fintype_card] at hc
    simp [hc,two_mul])
  exact ⟨F,E,g,n,t,_,_,_,hc,p.native_ground hp,(signaturePair a hp).circuits,
    (expansion_iff_bounded a hp hm).mpr hb,mt (expansion_iff_bounded a hp (by omega)).mp hf⟩

theorem sharp (m : ℕ) (hm : 3 ≤ m) :
    ∃ (F E : Type) (_ : CommGroupWithZero F) (_ : NullRelation F) (_ : Tract F)
      (_ : Fintype E) (M : Matroid E) (X : Set (E → F)), Nat.card E = 2*m ∧
      IsSignature M.IsCircuit X ∧ CircuitExpansion M X m ∧ ¬ CircuitExpansion M X (m+1) := by
  obtain ⟨F,E,g,n,t,f,M,X,hc,_,h⟩ := sharp_full m hm
  exact ⟨F,E,g,n,t,f,M,X,hc,h⟩

open MatroidSignedComplement

theorem opposite_parallel :
    let hp : parallel.Strong := rankOne_strong _ _
    let M := parallel.native hp.weak
    let X := parallel.circuitVectors (Equiv.refl Pair)
    (∀ m, CircuitExpansion M X m) ∧ (fun _ => (1 : ℚ)) ∈ rows M X := by
  intro hp M X
  have p := signaturePair (Equiv.refl Pair) hp.weak
  constructor
  · intro m
    exact (WeakCircuits.strong_iff (WeakSignatures.ofCoordinates (Equiv.refl Pair) parallel hp.weak)).mpr
      ((strong_iff_orthogonal _ hp.weak).mp hp) m
  obtain ⟨_,_,_,hy,_,_,rfl,_⟩ := MatroidSignatureOrthogonality.opposite
  rwa [← FundamentalRows.unique (parallel.native_ground hp.weak) p]

theorem rank_zero (s : ℕ) :
    let a := Equiv.refl (Fin 0 ⊕ Fin s)
    let S := WeakCircuits.weak a (WeakCoefficientMatroid.mk (rankZero (F := ℚ)) rankZero_strong.weak)
    rows S.matroid S.circuits = ∅ := by
  intro a S
  refine (FundamentalRows.unique S.ground (signaturePair a (rankZero_strong (F := ℚ)).weak)).symm.trans ?_
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,_,i,_⟩
  exact Fin.elim0 i

theorem full_rank (r : ℕ) (S : WeakCircuits ℚ (Fin r ⊕ Fin 0) r) : S.circuits = ∅ := by
  obtain ⟨P,rfl⟩ := (WeakCircuits.weak (Equiv.refl _)).surjective S
  induction P using Quotient.inductionOn with
  | _ p =>
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_,_,i,_⟩
    exact Fin.elim0 i

end Examples.MatroidCircuitExpansion

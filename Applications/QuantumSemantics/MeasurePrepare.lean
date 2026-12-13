import Applications.QuantumSemantics.Copy
import Mathlib.Analysis.Matrix.Order

/-! Finite measure-and-prepare factorizations and their action on references. -/

namespace QuantumSemantics
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {A B C D E F I J R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F] [Fintype I] [Fintype J] [Fintype R]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq R]

/-- Cone of finite sums of positive product operators. Weights are absorbed
into the factors, including null outcomes. -/
def Separable (ρ : Operator (A × R)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → Operator A) (v : I → Operator R),
    (∀ i, (u i).PosSemidef) ∧ (∀ i, (v i).PosSemidef) ∧ ρ = ∑ i, u i ⊗ₖ v i

namespace Channel

structure Preparation (A B I : Type) [Fintype A] [Fintype B] [DecidableEq A] [Fintype I] where
  effect : I → Operator A
  positive : ∀ i, (effect i).PosSemidef
  complete : ∑ i, effect i = 1
  out : I → Operator B
  valid : ∀ i, (out i).PosSemidef
  unit : ∀ i, (out i).trace = 1

def Preparation.apply (p : Preparation A B I) (ρ : Operator A) :=
  ∑ i, (p.effect i * ρ).trace • p.out i

def MeasurePrepare (c : Channel A B E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Preparation A B I), ∀ ρ, c.run ρ = p.apply ρ

def conditional (M : Operator A) (ρ : Operator (A × R)) : Operator R :=
  Matrix.of fun i j => (M * block ρ i j).trace

theorem conditional_pos {M : Operator A} {ρ : Operator (A × R)}
    (hm : M.PosSemidef) (hρ : ρ.PosSemidef) : (conditional M ρ).PosSemidef := by
  let V : Matrix ((A × R) × A) R ℂ := Matrix.of fun x i =>
    if x.1.2 = i ∧ x.1.1 = x.2 then 1 else 0
  have he : conditional M ρ = Vᴴ * (ρ ⊗ₖ Mᵀ) * V := by
    ext i j
    simp [V, conditional, trace, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      conjTranspose_apply, apply_ite (starRingEnd ℂ), ite_and, block]
    simp [mul_comm]
  rw [he]
  exact (hρ.kronecker hm.transpose).conjTranspose_mul_mul_same _

omit [DecidableEq B] in
theorem reference_formula (c : Channel A B E) (p : Preparation A B I)
    (h : ∀ ρ, c.run ρ = p.apply ρ) (ρ : Operator (A × R)) :
    c.extend.run ρ = ∑ i, p.out i ⊗ₖ conditional (p.effect i) ρ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he := congrFun (congrFun ((block_extend c ρ i j).trans (h _)) a) b
  refine he.trans ?_
  simp [Preparation.apply, Matrix.sum_apply, kroneckerMap_apply, conditional, mul_comm]

omit [DecidableEq B] in
theorem MeasurePrepare.separable {c : Channel A B E} (hc : MeasurePrepare c)
    {ρ : Operator (A × R)} (hρ : ρ.PosSemidef) : Separable (c.extend.run ρ) := by
  obtain ⟨I,inst,p,h⟩ := hc
  exact ⟨I,inst,p.out,fun i => conditional (p.effect i) ρ,p.valid,
    fun i => conditional_pos (p.positive i) hρ, reference_formula c p h ρ⟩

omit [DecidableEq B] in
theorem pull_trace (c : Channel A B E) (M : Operator B) (ρ : Operator A) :
    (Copy.pull c M * ρ).trace = (M * c.run ρ).trace := by
  simp only [Copy.pull, run, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc M, trace_mul_cycle (M * c.op e) ρ (c.op e)ᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq C] in
theorem MeasurePrepare.pre {c : Channel B C F} (hc : MeasurePrepare c)
    (d : Channel A B E) : MeasurePrepare (c.comp d) := by
  obtain ⟨I,inst,p,h⟩ := hc
  let q : Preparation A C I :=
    { effect := fun i => Copy.pull d (p.effect i)
      positive := fun i => posSemidef_sum _ fun _ _ =>
        (p.positive i).conjTranspose_mul_mul_same _
      complete := by
        unfold Copy.pull
        rw [Finset.sum_comm]
        simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, p.complete, Matrix.mul_one]
        exact d.complete
      out := p.out
      valid := p.valid
      unit := p.unit }
  refine ⟨I,inst,q,fun ρ => ?_⟩
  simp only [run_comp, h, Preparation.apply, q, pull_trace]

omit [DecidableEq C] in
theorem MeasurePrepare.post {c : Channel A B E} (hc : MeasurePrepare c)
    (d : Channel B C F) : MeasurePrepare (d.comp c) := by
  obtain ⟨I,inst,p,h⟩ := hc
  let q : Preparation A C I :=
    { effect := p.effect
      positive := p.positive
      complete := p.complete
      out := fun i => d.run (p.out i)
      valid := fun i => posSemidef_sum _ fun _ _ => (p.valid i).mul_mul_conjTranspose_same _
      unit := fun i => (trace_run d _).trans (p.unit i) }
  refine ⟨I,inst,q,fun ρ => ?_⟩
  rw [run_comp, h]
  simp only [Preparation.apply, q, run, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq B] in
theorem preparation_iff (c : Channel A B E) (p : Preparation A B I) :
    (∀ ρ, c.run ρ = p.apply ρ) ↔
      ∀ x y i j, ∑ e, c.op e x i * star (c.op e y j) =
        ∑ k, p.effect k j i * p.out k x y := by
  constructor
  · intro h x y i j
    have he := congrFun (congrFun (h (single i j 1)) x) y
    simpa [run_apply, Preparation.apply, Matrix.sum_apply, trace_mul_single,
      single_apply, ite_and] using he
  · intro h ρ
    ext x y
    rw [run_apply, Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
      simp only [show ∀ a b d : ℂ, a * b * star d = a * star d * b from fun a b d => by ring,
        ← Finset.sum_mul, h]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Preparation.apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      trace, diag_apply, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem tensor_sum (u : I → Operator A) (v : J → Operator B) :
    ∑ k : I × J, u k.1 ⊗ₖ v k.2 = (∑ i, u i) ⊗ₖ (∑ j, v j) := by
  ext
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]

def tensor (c : Channel A B E) (d : Channel C D F) : Channel (A × C) (B × D) (E × F) where
  op k := c.op k.1 ⊗ₖ d.op k.2
  complete := by
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul]
    rw [tensor_sum (fun i => (c.op i)ᴴ * c.op i) (fun j => (d.op j)ᴴ * d.op j),
      c.complete, d.complete, one_kronecker_one]

omit [DecidableEq B] [DecidableEq D] in
theorem MeasurePrepare.tensor {c : Channel A B E} {d : Channel C D F}
    (hc : MeasurePrepare c) (hd : MeasurePrepare d) : MeasurePrepare (c.tensor d) := by
  obtain ⟨I,inst,p,hp⟩ := hc
  obtain ⟨J,inst',q,hq⟩ := hd
  let pq : Preparation (A × C) (B × D) (I × J) :=
    { effect := fun k => p.effect k.1 ⊗ₖ q.effect k.2
      positive := fun k => (p.positive k.1).kronecker (q.positive k.2)
      complete := by rw [tensor_sum, p.complete, q.complete, one_kronecker_one]
      out := fun k => p.out k.1 ⊗ₖ q.out k.2
      valid := fun k => (p.valid k.1).kronecker (q.valid k.2)
      unit := fun k => by rw [trace_kronecker, p.unit, q.unit, one_mul] }
  refine ⟨_,inferInstance,pq,(preparation_iff _ _).mpr ?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨i,l⟩ ⟨j,r⟩
  have he := congrArg₂ (· * ·) ((preparation_iff c p).mp hp x y i j)
    ((preparation_iff d q).mp hq a b l r)
  simp only [Finset.sum_mul, Finset.mul_sum] at he
  simp only [Channel.tensor, pq, Fintype.sum_prod_type, kroneckerMap_apply, star_mul]
  convert he using 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    apply Finset.sum_congr rfl <;> intro f _ <;> ring

/-- Package the varying register types of a nonempty tensor power. -/
structure Batch where
  input : Type
  output : Type
  env : Type
  inputFinite : Fintype input
  outputFinite : Fintype output
  envFinite : Fintype env
  inputEq : DecidableEq input
  outputEq : DecidableEq output
  map : letI := inputFinite; letI := outputFinite; letI := envFinite
        letI := inputEq; Channel input output env

attribute [instance] Batch.inputFinite Batch.outputFinite Batch.envFinite Batch.inputEq Batch.outputEq

/-- Index k denotes k+1 independent uses. The joint input need not factor. -/
def batch (c : Channel A B E) : ℕ → Batch
  | 0 => ⟨A,B,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,c⟩
  | k+1 =>
    let b := batch c k
    ⟨A × b.input, B × b.output, E × b.env, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, c.tensor b.map⟩

theorem MeasurePrepare.batch {c : Channel A B E} (hc : MeasurePrepare c) (k : ℕ) :
    MeasurePrepare (c.batch k).map := by
  induction k with
  | zero => exact hc
  | succ k ih => exact hc.tensor ih


/-- The only link between the two joint channels is the tensor power.
The reference is untouched and there is no bypass or shared ancilla. -/
theorem MeasurePrepare.coded {c : Channel A B E} (hc : MeasurePrepare c) (k : ℕ)
    {G : Type} [Fintype G] (encoder : Channel C (c.batch k).input F)
    (decoder : Channel (c.batch k).output C G)
    {ρ : Operator (C × R)} (hρ : ρ.PosSemidef) :
    Separable ((decoder.comp ((c.batch k).map.comp encoder)).extend.run ρ) :=
  (((hc.batch k).pre encoder).post decoder).separable hρ

theorem MeasurePrepare.no_transmission {c : Channel A B E} (hc : MeasurePrepare c) (k : ℕ)
    {G : Type} [Fintype G] (encoder : Channel C (c.batch k).input F)
    (decoder : Channel (c.batch k).output C G)
    {ρ : Operator (C × R)} (hρ : ρ.PosSemidef) (hne : ¬ Separable ρ) :
    (decoder.comp ((c.batch k).map.comp encoder)).extend.run ρ ≠ ρ :=
  fun he => hne (he ▸ hc.coded k encoder decoder hρ)

end Channel

def partialTranspose (ρ : Operator (A × R)) : Operator (A × R) :=
  Matrix.of fun i j => ρ (j.1,i.2) (i.1,j.2)

omit [DecidableEq A] [DecidableEq R] in
theorem Separable.partialTranspose_posSemidef {ρ : Operator (A × R)} (h : Separable ρ) :
    (partialTranspose ρ).PosSemidef := by
  obtain ⟨I,inst,u,v,hu,hv,rfl⟩ := h
  have he : partialTranspose (∑ i, u i ⊗ₖ v i) = ∑ i, (u i)ᵀ ⊗ₖ v i := by
    ext
    simp [partialTranspose, Matrix.sum_apply, kroneckerMap_apply]
  rw [he]
  exact posSemidef_sum _ fun i _ => (hu i).transpose.kronecker (hv i)

end
end QuantumSemantics

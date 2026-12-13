import Mathlib.RingTheory.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A normal form for the rank-15 Weil example, over arbitrary coefficient rings. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.WeilFifteen
open MvPolynomial

abbrev Poly (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
abbrev Index := Fin 7 ⊕ Fin 4 ⊕ Fin 4

variable (R : Type*) [CommRing R]

def term (a b : ℕ) : Poly R := X 0 ^ a * X 1 ^ b

theorem term_mul (a b c d : ℕ) : term R a b * term R c d = term R (a+c) (b+d) := by
  simp only [term, pow_add]
  ac_rfl

/-- Two inhomogeneous relations and every monomial of degree seven. -/
def relations : Set (Poly R) :=
  insert (term R 3 0 + term R 0 4) (insert (term R 4 0 + term R 0 5)
    {p | ∃ a b, a + b = 7 ∧ p = term R a b})

def ideal : Ideal (Poly R) := Ideal.span (relations R)
abbrev WeilAlgebra := Poly R ⧸ ideal R
abbrev proj := Ideal.Quotient.mkₐ R (ideal R)

/-- Coordinate vector of yᵈ, including the truncation at degree seven. -/
def pureY (d : ℕ) : Index →₀ R :=
  if h : d < 7 then Finsupp.single (.inl ⟨d,h⟩) 1 else 0

/-- In the quotient, x³ = −y⁴ and x y⁴ = y⁵. Thus a term containing
x³ becomes a pure power of y with a sign and one extra degree. -/
def reduce (a b : ℕ) : Index →₀ R :=
  if 3 ≤ a then -pureY R (a+b+1) else
  if h : b < 4 then
    if a = 1 then Finsupp.single (.inr (.inl ⟨b,h⟩)) 1 else
    if a = 2 then Finsupp.single (.inr (.inr ⟨b,h⟩)) 1 else pureY R b
  else pureY R (a+b)

/-- Extend the reduction of power products by linearity. -/
def normal : Poly R →ₗ[R] (Index →₀ R) :=
  (basisMonomials (Fin 2) R).constr R fun s => reduce R (s 0) (s 1)

theorem normal_term (a b : ℕ) : normal R (term R a b) = reduce R a b := by
  have e := (basisMonomials (Fin 2) R).constr_basis R
    (fun s => reduce R (s 0) (s 1)) (Finsupp.single 0 a + Finsupp.single 1 b)
  simpa [normal, term, X_pow_eq_monomial, monomial_mul_monomial, coe_basisMonomials,
    Finsupp.single_apply] using e

private theorem reduce_high {a b : ℕ} (h : 7 ≤ a + b) : reduce R a b = 0 := by
  unfold reduce pureY
  split_ifs <;> first | rfl | omega | exact neg_zero

private theorem reduce_y (a b : ℕ) (h : 4 ≤ b) :
    reduce R a b = pureY R (a+b) := by
  by_cases ha : 3 ≤ a
  · rw [reduce_high R (by omega), pureY, dite_eq_right (by omega)]
  · simp [reduce, ha, show ¬ b < 4 by omega]

private theorem normal_mul_rel (a b : ℕ) {p : Poly R} (h : p ∈ relations R) :
    normal R (term R a b * p) = 0 := by
  rcases h with rfl | rfl | ⟨c,d,e,rfl⟩
  · rw [mul_add, map_add, term_mul, term_mul, normal_term, normal_term, reduce_y R _ (b+4) (by omega)]
    rw [reduce, ite_eq_left (by omega), show a + 3 + (b + 0) + 1 = a + 0 + (b + 4) by omega, neg_add_cancel]
  · rw [mul_add, map_add, term_mul, term_mul, normal_term, normal_term, reduce_y R _ (b+5) (by omega)]
    rw [reduce, ite_eq_left (by omega), show a + 4 + (b + 0) + 1 = a + 0 + (b + 5) by omega, neg_add_cancel]
  · rw [term_mul, normal_term, reduce_high R (by omega)]

private theorem by_terms (P : Poly R → Prop) (h : ∀ a b, P (term R a b))
    (add : ∀ p q, P p → P q → P (p+q)) (smul : ∀ (r : R) p, P p → P (r • p)) (p : Poly R) :
    P p := by
  refine induction_on' p (fun s r => ?_) add
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simpa only [Algebra.smul_def, algebraMap_eq, term] using smul r _ (h (s 0) (s 1))

theorem normal_zero {p : Poly R} (hp : p ∈ ideal R) : normal R p = 0 := by
  suffices ∀ q, normal R (q * p) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem x hx =>
    refine by_terms R (fun q => normal R (q*x) = 0) (fun a b => normal_mul_rel R a b hx) ?_ ?_
    · intro p q h k; rw [add_mul, map_add, h, k, add_zero]
    · intro r p h; rw [smul_mul_assoc, map_smul, h, smul_zero]
  | zero => simp
  | add _ _ _ _ h k => intro q; rw [mul_add, map_add, h, k, add_zero]
  | smul r _ _ h => intro q; rw [smul_eq_mul, ← mul_assoc]; apply h

/-- The reduction descends through the ten defining relations. -/
def encode : WeilAlgebra R →ₗ[R] (Index →₀ R) :=
  ((ideal R).restrictScalars R).liftQ (normal R) fun _ h => normal_zero R h

theorem encode_proj (p : Poly R) : encode R (proj R p) = normal R p := rfl

/-- The three rows of the basis have lengths seven, four and four. -/
def basisTerm : Index → Poly R
  | .inl b => term R 0 b
  | .inr (.inl b) => term R 1 b
  | .inr (.inr b) => term R 2 b

/-- Interpret coordinates as a linear combination of residue classes. -/
def decode : (Index →₀ R) →ₗ[R] WeilAlgebra R :=
  Finsupp.linearCombination R (fun i => proj R (basisTerm R i))

theorem encode_basis (i : Index) :
    encode R (proj R (basisTerm R i)) = Finsupp.single i 1 := by
  rw [encode_proj]
  rcases i with b | (b | b)
  · rw [basisTerm, normal_term]
    simp [reduce, pureY, b.isLt]
  · rw [basisTerm, normal_term]
    simp [reduce, b.isLt]
  · rw [basisTerm, normal_term]
    simp [reduce, b.isLt]

theorem encode_decode (v : Index →₀ R) : encode R (decode R v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | single i r => rw [decode, Finsupp.linearCombination_single, map_smul, encode_basis,
      Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem vanish {p : Poly R} (h : p ∈ relations R) : proj R p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)

theorem high_zero {a b : ℕ} (h : 7 ≤ a + b) : proj R (term R a b) = 0 := by
  let i := min a 7
  let j := 7 - i
  have e : proj R (term R i j) = 0 := vanish R (Or.inr (Or.inr ⟨i,j,by omega,rfl⟩))
  have hf : term R a b = term R i j * term R (a-i) (b-j) := by
    rw [term_mul, show i+(a-i)=a by omega, show j+(b-j)=b by omega]
  rw [hf, map_mul, e, zero_mul]

theorem cube : proj R (term R 3 0) = -proj R (term R 0 4) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  exact vanish R (Or.inl rfl)

theorem fourth : proj R (term R 4 0) = -proj R (term R 0 5) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  exact vanish R (Or.inr (Or.inl rfl))

theorem overlap : proj R (term R 1 4) = proj R (term R 0 5) := by
  rw [← neg_inj, ← fourth]
  calc
    -proj R (term R 1 4) = -(proj R (term R 1 0) * proj R (term R 0 4)) := by
      rw [← map_mul, term_mul]
    _ = proj R (term R 1 0) * proj R (term R 3 0) := by
      rw [cube]
      exact (mul_neg (proj R (term R 1 0)) (proj R (term R 0 4))).symm
    _ = proj R (term R 4 0) := by rw [← map_mul, term_mul]

theorem absorb (a b : ℕ) (h : 4 ≤ b) :
    proj R (term R a b) = proj R (term R 0 (a+b)) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have e := congrArg (fun z => proj R (term R a (b-4)) * z) (overlap R)
    simp only [← map_mul, term_mul, add_zero, Nat.sub_add_cancel h] at e
    rw [e, ih _ (by omega), show a+(b-4+5) = a.succ+b by omega]

private theorem decode_pureY (d : ℕ) : decode R (pureY R d) = proj R (term R 0 d) := by
  unfold pureY
  split
  · rw [decode, Finsupp.linearCombination_single, one_smul]
    rfl
  · rw [map_zero, high_zero R (by omega)]

theorem decode_reduce (a b : ℕ) : decode R (reduce R a b) = proj R (term R a b) := by
  unfold reduce
  split
  · have e : term R a b = term R 3 0 * term R (a-3) b := by
      rw [term_mul, show 3+(a-3)=a by omega, zero_add]
    rw [map_neg, decode_pureY, e, map_mul, cube, neg_mul (proj R (term R 0 4)) (proj R (term R (a-3) b)), ← map_mul, term_mul,
      absorb R (0+(a-3)) (4+b) (by omega), show 0+(a-3)+(4+b)=a+b+1 by omega]
  split
  · rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl | rfl | rfl
    · simp [decode_pureY]
    · simp [decode, Finsupp.linearCombination_single, basisTerm]
    · simp [decode, Finsupp.linearCombination_single, basisTerm]
  · rw [decode_pureY, absorb R a b (by omega)]

theorem decode_encode (q : WeilAlgebra R) : decode R (encode R q) = q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  change decode R (encode R (proj R p)) = proj R p
  refine by_terms R (fun t => decode R (encode R (proj R t)) = proj R t) ?_ ?_ ?_ p
  · intro a b; rw [encode_proj, normal_term, decode_reduce]
  · intro x y h k; rw [map_add, map_add, map_add, h, k]
  · intro r x h; rw [map_smul, map_smul, map_smul, h]

/-- Unique normal coordinates, without a hypothesis on the characteristic. -/
def normalEquiv : WeilAlgebra R ≃ₗ[R] (Index →₀ R) :=
  LinearEquiv.ofLinearMap (encode R) (decode R) (LinearMap.ext (encode_decode R))
    (LinearMap.ext (decode_encode R))

/-- The basis in the quotient is ordered by increasing x exponent. -/
def basis : Module.Basis Index R (WeilAlgebra R) := Module.Basis.ofRepr (normalEquiv R)

theorem rank_fifteen [Nontrivial R] : Module.finrank R (WeilAlgebra R) = 15 := by
  rw [Module.finrank_eq_card_basis (basis R)]
  simp [Index]

/-- A separate carrier avoids changing the standard pointwise operations on functions. -/
def Coordinates := Index →₀ R

/-- Read a vector in the quotient, with inverse given by polynomial reduction. -/
def read : Coordinates R ≃ WeilAlgebra R := (normalEquiv R).symm.toEquiv

instance : CommRing (Coordinates R) := (read R).commRing
instance : Algebra R (Coordinates R) := (read R).algebra R

/-- The algebra structure on coordinates is transported along the proven bijection. -/
def presentation : WeilAlgebra R ≃ₐ[R] Coordinates R := ((read R).algEquiv R).symm

/-- Multiplication can be computed from the two polynomials representing the inputs. -/
theorem presentation_mul (p q : Poly R) :
    presentation R (proj R p) * presentation R (proj R q) =
      (show Coordinates R from normal R (p*q)) := by
  rw [← map_mul, ← map_mul]
  rfl

/-- Expand coordinates before multiplying and reducing in the polynomial ring. -/
def expand := Finsupp.linearCombination R (basisTerm R)

theorem proj_expand (v : Index →₀ R) : proj R (expand R v) = decode R v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, h, k, map_add]
  | single i r => simp [expand, decode]

theorem coordinates_mul (v w : Index →₀ R) :
    (show Coordinates R from v) * (show Coordinates R from w) =
      (show Coordinates R from normal R (expand R v * expand R w)) := by
  rw [← presentation_mul, proj_expand, proj_expand]
  exact congrArg₂ (· * ·) (encode_decode R v).symm (encode_decode R w).symm

private theorem constant_rel {p : Poly R} (h : p ∈ relations R) :
    constantCoeff p = 0 := by
  rcases h with rfl | rfl | ⟨a,b,e,rfl⟩
  · simp [term]
  · simp [term]
  · rcases show a ≠ 0 ∨ b ≠ 0 by omega with h | h <;> simp [term, h]

/-- Evaluation at the origin factors through the defining relations. -/
def augmentation : WeilAlgebra R →+* R :=
  Ideal.Quotient.lift (ideal R) constantCoeff
    (fun _ hp => (show ideal R ≤ RingHom.ker constantCoeff from
      Ideal.span_le.mpr fun _ h => constant_rel R h) hp)

theorem augmentation_proj (p : Poly R) :
    augmentation R (proj R p) = constantCoeff p := rfl

theorem augmentation_constant (r : R) : augmentation R (proj R (C r)) = r := by
  rw [augmentation_proj, constantCoeff_C]

theorem augmentation_ker : RingHom.ker (augmentation R) =
    Ideal.span {proj R (X 0), proj R (X 1)} := by
  apply le_antisymm
  · intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change constantCoeff p = 0 → proj R p ∈ _
    suffices proj R p - proj R (C (constantCoeff p)) ∈
        Ideal.span {proj R (X 0), proj R (X 1)} by
      intro h; simpa [h] using this
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb
    | mul_X p i _ =>
      simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
      apply Ideal.mul_mem_left
      fin_cases i <;> apply Ideal.subset_span <;> simp
  · apply Ideal.span_le.mpr
    rintro _ (rfl | h)
    · exact constantCoeff_X _ _
    · rw [Set.mem_singleton_iff] at h; subst_vars; exact constantCoeff_X _ _

private theorem powers (n : ℕ) : RingHom.ker (augmentation R) ^ n ≤
    Ideal.span {p | ∃ a b, a+b=n ∧ p=proj R (term R a b)} := by
  induction n with
  | zero =>
    rw [pow_zero (RingHom.ker (augmentation R)), Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0,0,rfl,by simp [term]⟩
  | succ n ih =>
    rw [pow_succ (RingHom.ker (augmentation R)) n]
    refine le_trans (mul_le_mul_left ih (RingHom.ker (augmentation R))) ?_
    rw [augmentation_ker, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x, ⟨a,b,e,rfl⟩,y,hy,rfl⟩
    apply Ideal.subset_span
    rcases hy with rfl | h
    · refine ⟨a+1,b,by omega,?_⟩
      dsimp only; rw [← map_mul]; congr 1; simp only [term,pow_succ]; ring
    · rw [Set.mem_singleton_iff] at h; subst y
      refine ⟨a,b+1,by omega,?_⟩
      dsimp only; rw [← map_mul]; congr 1; simp only [term,pow_succ]; ring

theorem nilpotent : RingHom.ker (augmentation R) ^ 7 = ⊥ := by
  refine bot_unique ((powers R 7).trans (Ideal.span_le.mpr ?_))
  rintro _ ⟨a,b,h,rfl⟩
  exact high_zero R h.ge

theorem sixth_ne_zero [Nontrivial R] : proj R (term R 0 6) ≠ 0 := by
  intro h
  have e := encode_basis R (.inl 6)
  change encode R (proj R (term R 0 6)) = _ at e
  rw [h, map_zero] at e
  exact one_ne_zero (Finsupp.single_eq_zero.mp e.symm)

section Change
variable {R} {S T : Type*} [CommRing S] [CommRing T] (f : R →+* S)

theorem map_term (a b : ℕ) : MvPolynomial.map f (term R a b) = term S a b := by
  simp [term]

/-- Map coefficients, keeping the two indeterminates fixed. -/
def changeRing : WeilAlgebra R →+* WeilAlgebra S :=
  Ideal.quotientMap (ideal S) (MvPolynomial.map f) (by
    apply Ideal.span_le.mpr
    intro p hp
    change MvPolynomial.map f p ∈ ideal S
    apply Ideal.subset_span
    rcases hp with rfl | rfl | ⟨a,b,h,rfl⟩
    · rw [map_add, map_term, map_term]; exact Or.inl rfl
    · rw [map_add, map_term, map_term]; exact Or.inr (Or.inl rfl)
    · rw [map_term]; exact Or.inr (Or.inr ⟨a,b,h,rfl⟩))

theorem change_proj (p : Poly R) :
    changeRing f (proj R p) = proj S (MvPolynomial.map f p) := rfl

theorem change_id : changeRing (RingHom.id R) = RingHom.id (WeilAlgebra R) := by
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change changeRing _ (proj R p) = proj R p
  rw [change_proj, MvPolynomial.map_id]

theorem change_comp (g : S →+* T) :
    (changeRing g).comp (changeRing f) = changeRing (g.comp f) := by
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change changeRing g (changeRing f (proj R p)) = changeRing _ (proj R p)
  rw [change_proj, change_proj, change_proj, map_map]

theorem change_generator (i : Fin 2) : changeRing f (proj R (X i)) = proj S (X i) := by
  rw [change_proj, map_X]

theorem change_augmentation (q : WeilAlgebra R) :
    augmentation S (changeRing f q) = f (augmentation R q) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective q
  change augmentation S (changeRing f (proj R p)) = f (augmentation R (proj R p))
  rw [change_proj, augmentation_proj, augmentation_proj]
  exact MvPolynomial.constantCoeff_map f p

theorem change_decode (v : Index →₀ R) :
    changeRing f (decode R v) = decode S (Finsupp.mapRange f f.map_zero v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, h, k, Finsupp.mapRange_add (map_add f), map_add]
  | single i r =>
    have e : MvPolynomial.map f (basisTerm R i) = basisTerm S i := by
      rcases i with b | (b | b) <;> simp [basisTerm, map_term]
    rw [Finsupp.mapRange_single, decode, decode, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, ← map_smul, ← map_smul, change_proj,
      Algebra.smul_def, algebraMap_eq, map_mul, map_C, e, Algebra.smul_def, algebraMap_eq]

theorem encode_change (q : WeilAlgebra R) :
    encode S (changeRing f q) = Finsupp.mapRange f f.map_zero (encode R q) := by
  apply (normalEquiv S).symm.injective
  change decode S _ = decode S _
  rw [decode_encode, ← change_decode, decode_encode]

end Change

theorem finitePresentation : Algebra.FinitePresentation R (WeilAlgebra R) := by
  refine ⟨2, proj R, Ideal.Quotient.mk_surjective, ?_⟩
  change (RingHom.ker (Ideal.Quotient.mk (ideal R))).FG
  rw [Ideal.mk_ker]
  apply Submodule.fg_span
  apply Set.Finite.insert
  apply Set.Finite.insert
  refine (Set.finite_range (fun a : Fin 8 => term R a (7 - a.val))).subset ?_
  rintro _ ⟨a, b, e, rfl⟩
  exact ⟨⟨a, by omega⟩, congrArg (term R a) (show 7 - a = b by omega)⟩

theorem kernel_fg : (RingHom.ker (augmentation R)).FG := by
  rw [augmentation_ker]
  exact Submodule.fg_span (Set.finite_singleton _ |>.insert _)

end Orbifolds.WeilFifteen

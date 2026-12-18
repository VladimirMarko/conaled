import Applications.Matroid.SyndromeProduct

/-! # Coordinate convolution as a sum over assignments

Products indexed by lists allow arbitrary semirings. Reindexing by the
set of labels requires commutative multiplication and an enumeration.
With cancellation, nonempty fibres may have zero coefficient. -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker Finset Convolution.Finite
variable {E R T : Type*} {r n : ℕ} (v : E → Fin r → Bit)
local instance : HasMulAntidiagonal (Index r) := finiteAntidiagonal _

section
variable [Semiring R] (f : E → Bit → R)

def weight (e : E) (z : Index r) : R :=
  ∑ b : Bit, if b • v e = z.toAdd then f e b else 0

def weighted : List E → Index r → R
  | [] => Convolution.Finite.unit
  | e :: xs => convolution (weight v f e) (weighted xs)

theorem map_weighted [Semiring T] (φ : R →+* T) (xs : List E) (z : Index r) :
    φ (weighted v f xs z) = weighted v (fun e b => φ (f e b)) xs z := by
  induction xs generalizing z with
  | nil => simp [weighted,Convolution.Finite.unit]
  | cons e xs ih =>
    rw [weighted,map_convolution,weighted]
    simp only [ih,weight,map_sum,apply_ite φ,map_zero]
    rfl

private theorem impulses (a b : Fin r → Bit) (x y : R) (z : Index r) :
    (∑ p ∈ mulAntidiagonal z, (if a = p.1.toAdd then x else 0) *
      (if b = p.2.toAdd then y else 0)) = if a+b = z.toAdd then x*y else 0 := by
  let t : Index r × Index r := (.ofAdd a,.ofAdd b)
  have ht : t ∈ mulAntidiagonal z ↔ a+b = z.toAdd := mem_mulAntidiagonal
  calc
    _ = ∑ p ∈ mulAntidiagonal z, if t = p then x*y else 0 := by
      refine sum_congr rfl fun p _ => ?_
      change (if t.1 = p.1 then x else 0) * (if t.2 = p.2 then y else 0) = _
      simp only [Prod.ext_iff]
      split_ifs <;> simp_all
    _ = _ := by simp only [sum_ite_eq,ht]

end

variable [CommSemiring R] (f : E → Bit → R)

/-- Without an injectivity hypothesis, choose bits independently per occurrence. -/
theorem occurrences (e : Fin n → E) (z : Index r) :
    weighted v f (List.ofFn e) z =
      ∑ w : Fin n → Bit, if (∑ i, w i • v (e i)) = z.toAdd then
        ∏ i, f (e i) (w i) else 0 := by
  induction n generalizing z with
  | zero =>
    rw [List.ofFn_zero,weighted,Fintype.sum_unique]
    simp [Convolution.Finite.unit,show (0 = z.toAdd) ↔ z = 1 from eq_comm (a := (1 : Index r))]
  | succ n ih =>
    rw [List.ofFn_succ,weighted,convolution,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)),Fintype.sum_prod_type]
    simp only [weight,ih,sum_mul,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [impulses,Fin.sum_univ_succ,Fin.prod_univ_succ]
    simp [Fin.consEquiv]

theorem assignments [Fintype E] [DecidableEq E] (e : Fin n ≃ E) (z : Fin r → Bit) :
    weighted v f (List.ofFn e) (.ofAdd z) =
      ∑ w : E → Bit, if columnMap v w = z then ∏ i, f i (w i) else 0 := by
  rw [occurrences]
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bit)) _ _ fun w => ?_
  have h : columnMap v w = ∑ i, w (e i) • v (e i) := by
    rw [Equiv.sum_comp e (fun x => w x • v x)]
    funext i
    change ∑ j, v j i * w j = _
    simp [Finset.sum_apply,mul_comm]
  change _ = if (∑ i, w (e i) • v (e i)) = z then ∏ i, f (e i) (w (e i)) else 0
  rw [h,Equiv.prod_comp e (fun x => f x (w x))]

end Applications.Matroid.SyndromeDecoder

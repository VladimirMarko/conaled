import Mathlib.Algebra.Tropical.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Minimum integer cost with the multiplicity of minimizers

Minimizing version of the counting tropical semiring of Liu, Wang and
Zhang, arXiv:2008.06888, Eq. (4). A hit stores the number of additional
witnesses after the first. There is only one empty result. -/
set_option autoImplicit false
set_option warningAsError true
namespace Convolution

inductive CostCount
  | impossible
  | hit (cost : ℤ) (extra : ℕ)
  deriving DecidableEq, Repr

namespace CostCount
open MinTropical

def cost : CostCount → WithTop ℤ
  | impossible => ⊤
  | hit z _ => ↑z

def count : CostCount → ℕ
  | impossible => 0
  | hit _ n => n+1

def single (z : ℤ) := hit z 0

private def choose : CostCount → CostCount → CostCount
  | impossible,x => x
  | x,impossible => x
  | hit a m,hit b n =>
    if a < b then hit a m else if b < a then hit b n else hit a (m+n+1)

private def combine : CostCount → CostCount → CostCount
  | hit a m,hit b n => hit (a+b) (m*n+m+n)
  | _,_ => impossible

private theorem symm (x y) : choose x y = choose y x := by
  cases x <;> cases y <;> simp only [choose]
  split_ifs <;> first | rfl | omega | congr 1 <;> omega

private theorem assoc (x y z) : choose (choose x y) z = choose x (choose y z) := by
  cases x <;> cases y <;> cases z <;> simp only [choose]
  all_goals split_ifs <;> simp only <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem comm (x y) : combine x y = combine y x := by
  cases x <;> cases y <;> simp only [combine]
  congr 1 <;> ring

private theorem distrib (x y z) :
    combine x (choose y z) = choose (combine x y) (combine x z) := by
  cases x <;> cases y <;> cases z <;> simp only [choose,combine]
  all_goals split_ifs <;> simp only <;> first | omega | (congr 1; ring)

instance : Zero CostCount := ⟨impossible⟩
instance : One CostCount := ⟨single 0⟩
instance : Add CostCount := ⟨choose⟩
instance : Mul CostCount := ⟨combine⟩

instance : CommSemiring CostCount where
  zero_add x := by cases x <;> rfl
  add_zero x := by cases x <;> rfl
  add_comm := symm
  add_assoc := assoc
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  one_mul x := by change combine (single 0) x = x; cases x <;> simp [single,combine]
  mul_one x := by change combine x (single 0) = x; cases x <;> simp [single,combine]
  mul_comm := comm
  mul_assoc x y z := by
    change combine (combine x y) z = combine x (combine y z)
    cases x <;> cases y <;> cases z <;> simp only [combine]
    congr 1 <;> ring
  left_distrib := distrib
  right_distrib x y z := by change combine (choose x y) z = choose (combine x z) (combine y z); rw [comm _ z,distrib,comm z x,comm z y]
  nsmul := nsmulRec

def forget : CostCount →+* MinTropical (WithTop ℤ) where
  toFun x := trop x.cost
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    apply untrop_injective
    change untrop (trop (choose x y).cost) = _
    rw [untrop_trop,untrop_add,untrop_trop,untrop_trop]
    cases x <;> cases y <;> simp [choose,cost]
    split_ifs <;> simp [min_def] <;> omega
  map_mul' x y := by
    apply untrop_injective
    change untrop (trop (combine x y).cost) = _
    rw [untrop_trop,untrop_mul,untrop_trop,untrop_trop]
    cases x <;> cases y <;> simp [combine,cost,WithTop.coe_add]

theorem count_mul (x y : CostCount) : (x*y).count = x.count * y.count := by
  change (combine x y).count = _
  cases x <;> cases y <;> simp [combine,count]
  ring

theorem single_add (a b : ℤ) : single (a+b) = single a * single b := rfl

theorem count_eq_zero (x : CostCount) : x.count = 0 ↔ x.cost = ⊤ := by
  cases x <;> simp [count,cost]

theorem cost_add (x y : CostCount) : (x+y).cost = min x.cost y.cost :=
  congrArg untrop (forget.map_add x y)

theorem count_add (x y : CostCount) :
    (x+y).count = (if x.cost ≤ y.cost then x.count else 0) +
      (if y.cost ≤ x.cost then y.count else 0) := by
  change (choose x y).count = _
  cases x <;> cases y <;> simp [choose,cost,count]
  split_ifs <;> simp <;> omega

/-- Count the terms attaining a lower bound, including the empty sum. -/
theorem count_at {A : Type*} (s : Finset A) (f : A → CostCount) (t : WithTop ℤ)
    (ht : t ≤ (∑ i ∈ s, f i).cost) :
    (if (∑ i ∈ s, f i).cost = t then (∑ i ∈ s, f i).count else 0) =
      ∑ i ∈ s, if (f i).cost = t then (f i).count else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    split <;> rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,cost_add,le_min_iff] at ht
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih ht.2,cost_add,count_add]
    generalize (f i).cost = a, (∑ i ∈ s, f i).cost = b at *
    obtain ⟨ha,hb⟩ := ht
    rcases ha.eq_or_lt with rfl|ha <;> rcases hb.eq_or_lt with rfl|hb
    · simp
    · simp [hb.le,hb.not_ge,hb.ne']
    · simp [ha.le,ha.not_ge,ha.ne']
    simp [ha.ne',hb.ne',(lt_min ha hb).ne']

end CostCount
end Convolution

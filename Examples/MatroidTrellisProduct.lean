import Applications.Matroid.SyndromeEvaluation
import Examples.MatroidCappedOrder
import Examples.MatroidSparseTrellis

/-! # Three comparisons on the same codes and a direct convolution replay -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidTrellisProduct
open Applications.Matroid FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder
open TrellisOrder TrellisOrder.Cloud TrellisOrder.Cloud.Sparse

def Distances {E : Type} [Fintype E] (d : ℕ) (C : Submodule Bit (E → Bit)) : Prop :=
  C ≠ ⊥ ∧ codeDual C ≠ ⊥ ∧
  (∀ w ∈ C, w ≠ 0 → d ≤ (Function.support w).ncard) ∧
  ∀ w ∈ codeDual C, w ≠ 0 → d ≤ (Function.support w).ncard

/-- Both profiles use all cuts for the cap. Ranks are summed before each
bit, and branches are counted by source, bit and target. -/
theorem simultaneous (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      Distances d C ∧
      DoubledGap (fun p : S ≃ Fin (Fintype.card S) => rankPeak p.symm C)
        (fun p => rankSum p.symm C) (2^n) k ∧
      DoubledGap (fun p : S ≃ Fin (Fintype.card S) => (canonical p.symm C).peak)
        (fun p => edges p.symm C) (2^n) k ∧
      Gap (col S) n k := by
  obtain ⟨n,S,hc,hd,ha,hb,g⟩ := MatroidSparseTrellis.separation d (2*k)
  refine ⟨n,S,⟨hc,hd,ha,hb⟩,g.ranks,g.branches,g.minimum,g.lower,g.upper,?_⟩
  intro p q hp hq
  obtain ⟨h,ht⟩ := g.ratio p q hp hq
  exact ⟨h,fun l f => (Nat.mul_le_mul_right _ (by omega : k ≤ 2*k)).trans_lt (ht l f)⟩

theorem rank_separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      Distances d C ∧ DoubledGap (fun p : S ≃ Fin (Fintype.card S) => rankPeak p.symm C)
        (fun p => rankSum p.symm C) (2^n) k := by
  obtain ⟨n,S,h,g,_⟩ := simultaneous d k
  exact ⟨n,S,h,g⟩

theorem edge_separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      Distances d C ∧ DoubledGap (fun p : S ≃ Fin (Fintype.card S) => (canonical p.symm C).peak)
        (fun p => edges p.symm C) (2^n) k := by
  obtain ⟨n,S,h,_,g,_⟩ := simultaneous d k
  exact ⟨n,S,h,g⟩

/-- Every permutation evaluates one product, for any single choice of
signed fees. Each attained optimum counts both bit trials per live key. -/
theorem evaluation_separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)), Distances d (dependencySpace (col S)) ∧
      ∀ fee, DoubledGap (livePeak (col S) fee) (trials (col S) fee) (2^n) k ∧
        ∀ p q : S ≃ Fin (Fintype.card S),
          score (col S) fee (List.ofFn p.symm) = score (col S) fee (List.ofFn q.symm) ∧
          trials (col S) fee p = tests q (col S) fee (List.ofFn p.symm) := by
  obtain ⟨n,S,h,_,_,g⟩ := simultaneous d k
  exact ⟨n,S,h,fun fee => ⟨g.evaluation fee,fun p q =>
    ⟨same_product _ _ p q,trials_tests _ _ p q⟩⟩⟩

open MatroidBlockOrder ColumnReduction

/-- A split replay exposes both the exact key set and all winning scores. -/
example (xs ys : List (Fin 17)) (h : xs ++ ys = List.ofFn p.symm)
    (fee : Fin 17 → Bit → ℤ) :
    let table := ((prepare p columns (xs ++ ys)).take xs.length).foldl (step fee) [initial]
    {z | ∃ x ∈ table, x.syndrome.get = z} = live columns fee xs ys ∧
      ∀ x ∈ table, score columns fee xs x.syndrome.get = ↑x.score :=
  pruned p columns fee (by rw [h]; exact List.nodup_ofFn.mpr p.symm.injective)
    (fun i => by rw [h]; exact List.mem_ofFn.mpr (p.symm.surjective i))

example (i : Fin 18) (fee : Fin 17 → Bit → ℤ) {A : Type} [Finite A]
    (f : dependencySpace columns → A)
    (hf : ∀ x y, f x = f y →
      continuations (dependencySpace columns) (beforeCut p.symm i) (x.val ∘ Subtype.val) =
      continuations (dependencySpace columns) (beforeCut p.symm i) (y.val ∘ Subtype.val)) :
    2 ^ cutDimension p.symm (dependencySpace columns) i ≤ Nat.card A := by
  rw [← live_count columns fee,layerSupport]
  have hd := List.nodup_ofFn.mpr p.symm.injective
  apply live_minimal columns fee hd.take hd.drop (by rw [before_labels,suffix]) f
  rwa [before_labels]


def loss (i : Fin 17) (b : Bit) : ℤ :=
  if b = 0 then 0 else (↑((11*i.val+4)%19) : ℤ) - 9

example {w : ℕ} : chooseAt p MatroidCappedOrder.blocks w = none ↔
    ¬ ∃ u, livePeak columns loss u ≤ 2^w :=
  no_order columns loss p (exact_blocks p columns q parts fibres mixed)

example {w : ℕ} {a : SubsetOrder.Entry (Fin 17)}
    (h : chooseAt p MatroidCappedOrder.blocks w = some a) :
    ∃ u : Fin 17 ≃ Fin 17, List.ofFn u.symm = a.order ∧
      Minimizes (livePeak columns loss) (trials columns loss) (2^w) u ∧
      trials columns loss u = a.value ∧
      let y := (decode p columns loss a.order).get ∘ p
      y ∈ dependencySpace columns ∧ score columns loss (List.ofFn p.symm) 0 =
        ↑(∑ e, loss e (y e)) :=
  selected columns loss p (exact_blocks p columns q parts fibres mixed) h

private def keys : List (Index 3) :=
  (List.finRange 8).map fun i => .ofAdd fun j => if i.val.testBit j.val then 1 else 0

/-- Materialize all eight values between direct convolutions. -/
private def cache (f : Index 3 → Cost) := keys.map fun z => (z,f z)

private def readCost (t : List (Index 3 × Cost)) (z : Index 3) := (t.lookup z).getD 0

private theorem cache_eq (f : Index 3 → Cost) : readCost (cache f) = f := by
  funext z
  have hall : ∀ a : Fin 3 → Bit, Multiplicative.ofAdd a ∈ keys := by decide
  have hz : z ∈ keys := hall z.toAdd
  unfold readCost cache
  clear hall
  generalize keys = xs at hz ⊢
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : z = a
    · subst z; simp
    simpa only [List.map_cons,List.lookup_cons,show (z == a) = false from beq_eq_false_iff_ne.mpr h] using ih ((List.mem_cons.mp hz).resolve_left h)

local instance : Finset.HasMulAntidiagonal (Index 3) := Convolution.Finite.finiteAntidiagonal _

private def direct : List (Fin 17) → List (Index 3 × Cost)
  | [] => cache Convolution.Finite.unit
  | i :: xs => cache (Convolution.Finite.convolution (factor columns loss i) (readCost (direct xs)))

theorem direct_eq (xs : List (Fin 17)) : readCost (direct xs) = product columns loss xs := by
  induction xs with
  | nil => exact cache_eq _
  | cons i xs ih => rw [direct,cache_eq,ih,product]

#eval show IO Unit from do
  let f := readCost (direct (List.finRange 17))
  let values := keys.map fun z => (MinTropical.untrop (f z)).untopD 99
  unless values == [-36,-35,-37,-36,-35,-36,-36,-37] do
    throw <| IO.userError s!"Unexpected direct product {values}"
  IO.println s!"Direct scores {values}"
  let search := MatroidCappedOrder.blocks
  unless (chooseAt p search 1).isNone do throw <| IO.userError "Two states accepted"
  for (w,count) in [(2,102),(3,98)] do
    let some a := chooseAt p search w | throw <| IO.userError "Feasible cap rejected"
    let x := decode p columns loss a.order
    let total := ((List.finRange 17).map fun i => loss i (x.get i)).sum
    unless a.value == count && tests p columns loss a.order == count &&
        MinTropical.untrop (f 1) == (↑total : WithTop ℤ) do
      throw <| IO.userError "Pruned replay disagrees"
    IO.println s!"cap={2^w} trials={count} cost={total}"
  let l := Equiv.refl (Fin 1)
  let zero := fun (_ : Fin 1) (_ : Fin 1) => (0 : Bit)
  let free := fun (_ : Fin 1) (_ : Bit) => (0 : ℤ)
  unless tests l zero free [0] == 2 && score zero free [0] 0 == 0 &&
      (decode l zero free [0]).get 0 == 0 do
    throw <| IO.userError "Two tied bits on a zero column"

end Examples.MatroidTrellisProduct

import Applications.AD.HoleSensitivity
import Applications.AD.SecondOrder
import Applications.Parallel.HigherChain

/-! Multilinearity sums over all coordinate words. Distinct holes
contribute precisely the terms indexed by injective words. -/
namespace Applications.AD.RepeatedSensitivity
open Applications.Containers Applications.Parallel HoleSensitivity
noncomputable section
open Classical
variable {n : ℕ} {I E F : Type} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Tensor (I E F : Type) [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => I → E) F

def term (L : Tensor I E F n) (v : Fin n → I → E) (w : Fin n → I) : F :=
  L (fun j => injection (w j) (v j (w j)))

theorem words (L : Tensor I E F n) (v : Fin n → I → E) :
    L v = ∑ w : Fin n → I, term L v w := by
  have h : (fun a => ∑ i, injection i (v a i)) = v := by
    funext a
    exact LinearMap.sum_single_apply (fun _ : I => E) (v a)
  have e := L.toMultilinearMap.map_sum (fun (a : Fin n) (i : I) => injection i (v a i))
  rw [h] at e
  exact e

theorem blocks (L : Tensor I E F n) (v : Fin n → I → E) :
    L v = ∑ c : OrderedFinpartition n, ∑ l : Fin c.length ↪ I,
      term L v (fun j => l (c.index j)) := by
  rw [words, ← (Blocks.classify I n).sum_comp, Fintype.sum_sigma]
  rfl

theorem separated (L : Tensor I E F n) (v : Fin n → I → E) :
    L v = (∑ w : Fin n ↪ I, term L v w) +
      ∑ w : {w : Fin n → I // ¬Function.Injective w}, term L v w := by
  let e : (Fin n ↪ I) ≃ {w : Fin n → I // Function.Injective w} :=
    ⟨fun w => ⟨w,w.injective⟩,fun w => ⟨w.1,w.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [words, ← Fintype.sum_subtype_add_sum_subtype Function.Injective (term L v),
    ← e.sum_comp]
  rfl

theorem distinct_only (L : Tensor I E F n) (v : Fin n → I → E)
    (h : ∀ w, ¬ Function.Injective w → term L v w = 0) :
    L v = ∑ w : Fin n ↪ I, term L v w := by
  have e : (∑ w : {w : Fin n → I // ¬Function.Injective w}, term L v w) = 0 :=
    Finset.sum_eq_zero (fun w _ => h _ w.2)
  rw [separated,e,add_zero]

/-- Equality for every direction tuple rules out cancellation as an explanation.
Isolate any repeated address word by supporting each direction on that coordinate. -/
theorem distinct_iff (L : Tensor I E F n) :
    (∀ v, L v = ∑ w : Fin n ↪ I, term L v w) ↔
      ∀ v w, ¬ Function.Injective w → term L v w = 0 := by
  refine ⟨?_,fun h v => distinct_only L v (h v)⟩
  intro h v w hw
  let z := fun j => injection (w j) (v j (w j))
  change L z = 0
  rw [h z]
  apply Finset.sum_eq_zero
  intro a _
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ w j := by
    by_contra! e
    exact hw (funext e ▸ a.injective)
  apply L.map_coord_zero j
  have hz : z j (a j) = 0 := by simp [z,injection,Pi.single_eq_of_ne hj]
  change injection (a j) (z j (a j)) = 0
  rw [hz,map_zero]

def choices (s : Shape) (n : ℕ) :
    Holes.Context Unit s n ≃ (Fin n ↪ Holes.Pos s) :=
  (HigherChain.frame Unit s n).trans
    ⟨Sigma.fst,fun e => ⟨e,fun _ => ()⟩,fun _ => rfl,fun _ => rfl⟩

theorem shape (s : Shape) [Fintype (Holes.Context Unit s n)] (L : Tensor (Holes.Pos s) E F n) (v : Fin n → Holes.Pos s → E)
    (h : ∀ w, ¬ Function.Injective w → term L v w = 0) :
    L v = ∑ c : Holes.Context Unit s n, term L v (choices s n c) := by
  rw [distinct_only L v h]
  exact ((choices s n).sum_comp (fun w => term L v w)).symm

theorem iterated (f : (I → E) → F) (x : I → E) (v : Fin n → I → E) :
    iteratedFDeriv ℝ n f x v =
      ∑ c : OrderedFinpartition n, ∑ l : Fin c.length ↪ I,
        term (iteratedFDeriv ℝ n f x) v (fun j => l (c.index j)) :=
  blocks _ _

theorem second (f : (I → E) → F) (x v u : I → E) :
    SecondOrder.second f x v u =
      ∑ c : OrderedFinpartition 2, ∑ l : Fin c.length ↪ I,
        term (iteratedFDeriv ℝ 2 f x) ![v,u] (fun j => l (c.index j)) := by
  rw [← blocks, iteratedFDeriv_two_apply]
  rfl

end
end Applications.AD.RepeatedSensitivity

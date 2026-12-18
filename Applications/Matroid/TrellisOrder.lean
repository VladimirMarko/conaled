import Applications.Matroid.TrellisDimension

/-! # Reconstructing an optimal label permutation -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction SubsetOrder
variable {E : Type*} [DecidableEq E] {n : ℕ}

/-- Read the stored witness in both directions. -/
def enumerate (xs : List E) (hl : xs.length = n) (hd : xs.Nodup) (hc : ∀ x, x ∈ xs) :
    Fin n ≃ E where
  toFun i := xs[i.val]'(by omega)
  invFun x := ⟨xs.idxOf x,by rw [← hl]; exact List.idxOf_lt_length_iff.mpr (hc x)⟩
  left_inv i := Fin.ext (hd.idxOf_getElem i.val (by omega))
  right_inv x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hc x))

theorem ofFn_enumerate (xs : List E) (hl : xs.length = n) (hd : xs.Nodup)
    (hc : ∀ x, x ∈ xs) : List.ofFn (enumerate xs hl hd hc) = xs := by
  apply List.ext_getElem
  · simp [hl]
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl

variable {k : Type*} [Field k] [DecidableEq k] [Fintype E]
  {r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → k) (o : Objective)

theorem optimal :
    Optimal (cost (dependencySpace v) o) (members p (2^n-1)) (optimize p v o) := by
  rw [optimize_check]
  exact solve_optimal p (law _ _)

theorem nodup_order : (optimize p v o).order.Nodup :=
  (optimal p v o).perm.symm.nodup (nodup p _)

theorem covers (x : E) : x ∈ (optimize p v o).order :=
  (optimal p v o).perm.mem_iff.mpr (mem_full _ _)

theorem length_order : (optimize p v o).order.length = n := by
  rw [(optimal p v o).perm.length_eq,members,List.length_map]
  simp [Nat.testBit_two_pow_sub_one]

def permutation : Fin n ≃ E :=
  enumerate (optimize p v o).order (length_order p v o) (nodup_order p v o) (covers p v o)

theorem permutation_order : List.ofFn (permutation p v o) = (optimize p v o).order :=
  ofFn_enumerate _ _ _ _

theorem attained :
    (optimize p v o).value = price (dependencySpace v) o (List.ofFn (permutation p v o)) := by
  rw [permutation_order]
  exact (optimal p v o).exact_value

theorem minimum (e : Fin n ≃ E) :
    (optimize p v o).value ≤ price (dependencySpace v) o (List.ofFn e) := by
  apply (optimal p v o).least
  exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr e.injective) (nodup p _)).mpr
    (fun x ↦ iff_of_true (List.mem_ofFn.mpr (e.surjective x)) (mem_full _ _))

end Applications.Matroid.TrellisOrder

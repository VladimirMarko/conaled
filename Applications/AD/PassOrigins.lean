import Applications.AD.WiringKernel
import Applications.AD.PathCoherence

/-! Label free occurrences before optimizing. A common label can have
many representatives on either side, or none. -/
noncomputable section
namespace Applications.AD.Scalar.Origin
open Applications.Containers.OpenTerm
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- A pass can retain grouping by old labels or merge labels by a
specified map. It must commute on all assignments to the new labels. -/
def Preserves (a : I → J) (t : Term I) (u : Term J) :=
  tie a (compile t) = compile u

theorem compose {a : I → J} {b : J → K} {t : Term I} {u : Term J} {v : Term K}
    (h : Preserves a t u) (k : Preserves b u v) : Preserves (b ∘ a) t v := by
  unfold Preserves at *
  rw [← tie_comp, h, k]

theorem inline (d : Term I) (b : Term (Fin 1 ⊕ I)) :
    Preserves id (letE d b) (b.subst (inlineArg d)) := by
  rw [Preserves, tie_id, beta]

theorem share (d : Term I) (b : Term (Fin 1 ⊕ I)) :
    Preserves id (b.subst (inlineArg d)) (letE d b) := by
  rw [Preserves, tie_id, beta]

/-- A replacement can itself be optimized. Compare the substituted
terms before identifying any of the remaining free names. -/
theorem nested {t u : Term I} {σ τ : I → Term J}
    (h : Preserves id t u) (k : ∀ i, Preserves id (σ i) (τ i)) :
    Preserves id (t.subst σ) (u.subst τ) := by
  simp only [Preserves, tie_id] at *
  apply DMap.ext
  intro x
  rw [correct,correct,subst,subst]
  have e : (fun i => eval realOps (σ i) x) = fun i => eval realOps (τ i) x := by
    funext i
    rw [← correct, ← correct, k]
  rw [e, ← correct, ← correct, h]

variable [DecidableEq I]

def group (t : Term I) (x : I → ℝ) (i : I) :=
  ∑ p ∈ Finset.univ.filter (fun p => (ports t).get p = i), weightAt t x p

/-- The exact local obligation for a request for every old group. -/
theorem criterion (t u : Term I) (x : I → ℝ) :
    (∀ i, group t x i = group u x i) ↔
      (compile t).derivative x = (compile u).derivative x :=
  (observe t u x).symm

theorem transport {t u : Term I} (h : Preserves id t u) (x : I → ℝ) (i : I) :
    group t x i = group u x i := by
  rw [Preserves,tie_id] at h
  exact (criterion _ _ _).mpr (by rw [h]) i

/-- Keep the inner address independent even when two of its inputs
have the same name. Group only copies of that address in the outer term. -/
def through (t : Term I) (σ : I → Term J) (x : J → ℝ) (i : I) (j : Addr (σ i)) :=
  ∑ p : {p : Addr t // (ports t).get p = i},
    weightAt (t.subst σ) x ((address t σ).symm
      ⟨p.1, cast (congrArg (fun r => Addr (σ r)) p.2.symm) j⟩)

omit [Fintype I] [Fintype J] in
theorem through_eq (t : Term I) (σ : I → Term J) (x : J → ℝ) (i : I) (j : Addr (σ i)) :
    through t σ x i j =
      group t (fun r => eval realOps (σ r) x) i * weightAt (σ i) x j := by
  rw [through,group,Finset.sum_mul]
  rw [Finset.sum_subtype _ (p := fun p => (ports t).get p = i) (by simp)]
  apply Finset.sum_congr rfl
  rintro ⟨p,rfl⟩ _
  exact weight_subst t σ x p j

omit [Fintype J] in
theorem copies {t u : Term I} (h : Preserves id t u) (σ : I → Term J)
    (x : J → ℝ) (i : I) (j : Addr (σ i)) :
    through t σ x i j = through u σ x i j := by
  rw [through_eq,through_eq,transport h]

end Applications.AD.Scalar.Origin

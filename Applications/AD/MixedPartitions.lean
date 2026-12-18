import Applications.AD.TowerRestriction

/-! Direct evaluation on arbitrary mixed coefficients. -/
noncomputable section
set_option autoImplicit false
namespace Applications.AD.DualTower
open SquareKit.SmoothAlgebra
attribute [local instance] Stage.ring Stage.scalar Stage.smooth

variable {k m n r : ℕ}

/-- For strictly increasing e, compute the coefficient on its image. Blocks are ordered
by increasing greatest label. Each block uses the corresponding input vector. -/
def partitions (f : Operation m) (z : Fin m → Cube n) (e : Fin k → Fin n) : ℝ :=
  ∑ c : OrderedFinpartition k,
    iteratedFDeriv ℝ c.length f.val (fun i => read n (fun _ => false) (z i))
      (fun j i => read n (mask (e ∘ c.emb j)) (z i))

theorem empty_seed (f : Operation m) (x : Fin m → ℝ) (v : Fin n → Fin m → ℝ) :
    read n (fun _ => false) (run n f (seed x n v)) = f.val x := by
  have h := read_seed_run f x v (Fin.elim0 : Fin 0 → Fin n) (fun i => Fin.elim0 i)
  have hm : mask (Fin.elim0 : Fin 0 → Fin n) = fun _ => false := by
    funext i
    simp [mask]
  rw [hm] at h
  exact h

/-- The partition rule on a pure inner evaluation with an arbitrary selection. -/
theorem partitions_seed (f : Operation m) (g : Fin m → Operation r)
    (x : Fin r → ℝ) (v : Fin n → Fin r → ℝ) (e : Fin k → Fin n) (he : StrictMono e) :
    read n (mask e) (run n f (fun i => run n (g i) (seed x n v))) =
      partitions f (fun i => run n (g i) (seed x n v)) e := by
  rw [← substitution, read_seed_run _ _ _ e he, substitution, block_runs, partitions]
  simp only [empty_seed]
  apply Finset.sum_congr rfl
  intro c _
  rw [full]
  congr 1
  funext j i
  exact (read_seed_run (g i) x v _ (he.comp (c.emb_strictMono j))).symm

/-- No hypothesis on the mixed inputs, including their base and highest terms. -/
theorem read_run (f : Operation m) (z : Fin m → Cube n)
    (e : Fin k → Fin n) (he : StrictMono e) :
    read n (mask e) (run n f z) = partitions f z e := by
  choose g hg using fun i => interpolate (z i)
  rw [← funext hg]
  exact partitions_seed f g 0 (axes n) e he

theorem empty_run (f : Operation m) (z : Fin m → Cube n) :
    read n (fun _ => false) (run n f z) = f.val (fun i => read n (fun _ => false) (z i)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun i => drop (z i))

theorem top_partitions (f : Operation m) (z : Fin m → Cube n) :
    top (run n f z) = partitions f z id := by
  have h := read_run f z id strictMono_id
  have hm : mask (id : Fin n → Fin n) = fun _ => true := by funext i; simp [mask]
  rw [hm] at h
  exact h

theorem partitions_face (f : Operation m) (z : Fin m → Cube n)
    (e : Fin k → Fin n) (he : StrictMono e) (s : Fin n → Bool) :
    partitions f (fun i => face n s (z i)) e =
      if mask e ≤ s then partitions f z e else 0 := by
  rw [← read_run _ _ _ he, ← face_run, read_face, read_run _ _ _ he]

theorem partitions_substitute (f : Operation m) (g : Fin m → Operation r) (z : Fin r → Cube n)
    (e : Fin k → Fin n) (he : StrictMono e) :
    partitions (substitute f g) z e = partitions f (fun i => run n (g i) z) e := by
  rw [← read_run _ _ _ he, substitution, read_run _ _ _ he]

theorem partitions_full (f : Operation m) (x : Fin m → ℝ) (v : Fin n → Fin m → ℝ) :
    partitions f (seed x n v) id = iteratedFDeriv ℝ n f.val x v :=
  (top_partitions _ _).symm.trans (full f x v)

theorem partitions_mixed (f : Operation m) (x u v w : Fin m → ℝ) :
    partitions (n := 2) f (MixedEvaluation.pack x u v w) id =
      SecondOrder.second f.val x u v + fderiv ℝ f.val x w := by
  refine (top_partitions (n := 2) f (MixedEvaluation.pack x u v w)).symm.trans ?_
  rw [← MixedEvaluation.mixed_coefficient, MixedEvaluation.evaluation]
  rfl

/-- Any Boolean face can be enumerated in label order, including the empty one. -/
theorem enumerate (s : Fin n → Bool) :
    ∃ k, ∃ e : Fin k → Fin n, StrictMono e ∧ mask e = s := by
  let S := Finset.univ.filter fun i => s i = true
  refine ⟨S.card, S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono, ?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [mask, decide_eq_true_eq]
  change i ∈ Set.range (S.orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp [S]

/-- A nested partition calculation without any inner tower evaluations. -/
theorem nested (f : Operation m) (g : Fin m → Operation r) (z : Fin r → Cube n)
    (e : Fin k → Fin n) (he : StrictMono e) :
    partitions (substitute f g) z e =
      ∑ c : OrderedFinpartition k,
        iteratedFDeriv ℝ c.length f.val
          (fun i => (g i).val (fun a => read n (fun _ => false) (z a)))
          (fun j i => partitions (g i) z (e ∘ c.emb j)) := by
  rw [partitions_substitute f g z e he, partitions]
  simp only [empty_run]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext j i
  exact read_run (g i) z _ (he.comp (c.emb_strictMono j))

end Applications.AD.DualTower

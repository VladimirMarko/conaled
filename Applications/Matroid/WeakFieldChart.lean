import Applications.Matroid.WeakFieldUniqueness

/-! # Reconstructing weak field coordinates by basis replacement minors -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
variable {k E : Type*} {r : ℕ}
section
open Coefficients
variable [CommGroupWithZero k] [NullRelation k] [Tract k]

/-- The row at e lists the normalized replacements of entries of b by e.
Keeping the replaced entry in position avoids any additional sign. -/
def replacementChart (p : PluckerCoordinates k E r) (b : Fin r → E) (e : E) (i : Fin r) : k :=
  p (Function.update b i e) / p b

theorem replacementChart_basis (p : PluckerCoordinates k E r) {b : Fin r → E}
    (hb : p b ≠ 0) (i j : Fin r) : replacementChart p b (b i) j = if i = j then 1 else 0 := by
  unfold replacementChart
  by_cases h : i = j
  · subst j
    simp [hb]
  · have hz := p.repeated (Function.update b j (b i)) i j h (by simp [h])
    simp [hz,h]

end

variable [Field k]

/-- For any normalized matrix, changing a basis row reads off a single entry. -/
theorem minor_update (v : E → Fin r → k) {b : Fin r → E}
    (hb : ∀ i j, v (b i) j = if i = j then 1 else 0) (i : Fin r) (e : E) :
    minor v (Function.update b i e) = v e i := by
  have he : Matrix.of (fun a j ↦ v (Function.update b i e a) j) =
      (1 : Matrix (Fin r) (Fin r) k).updateRow i (v e) := by
    ext a j
    by_cases h : a = i
    · subst a
      simp
    · simp [Function.update_of_ne h, Matrix.updateRow_ne h, hb, Matrix.one_apply]
  change Matrix.det (Matrix.of _) = _
  rw [he, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl

variable (p : PluckerCoordinates k E r) {b : Fin r → E}

theorem minor_replacement_basis (hb : p b ≠ 0) : minor (replacementChart p b) b = 1 := by
  have he : Matrix.of (fun i j ↦ replacementChart p b (b i) j) = 1 := by
    ext i j
    simp [replacementChart_basis p hb, Matrix.one_apply]
  exact (congrArg Matrix.det he).trans Matrix.det_one

theorem replacement_full (hb : p b ≠ 0) : ∃ x, minor (replacementChart p b) x ≠ 0 :=
  ⟨b, by rw [minor_replacement_basis p hb]; exact one_ne_zero⟩

/-- Maximal minors rescaled to recover the original basis value. -/
def replacementMinors (hb : p b ≠ 0) : PluckerCoordinates k E r :=
  (maximalMinors (replacementChart p b) (replacement_full p hb)).scale (Units.mk0 (p b) hb)

theorem replacementMinors_strong (hb : p b ≠ 0) : (replacementMinors p hb).Strong :=
  (maximalMinors_strong _ _).scale _

theorem agreeNear_replacement (hb : p b ≠ 0) :
    AgreeNear p (replacementMinors p hb) (Set.range b) := by
  unfold replacementMinors
  refine agreeNear_of_update hb ?_ ?_
  · simp [minor_replacement_basis p hb]
  · intro i e
    simp only [PluckerCoordinates.scale_apply, Units.val_mk0, maximalMinors_apply,
      minor_update _ (replacementChart_basis p hb), replacementChart]
    exact (mul_div_cancel₀ _ hb).symm

/-- Matching the basis and single replacements suffices, without assuming
that any other maximal minor has the prescribed support. -/
theorem replacement_eq (hp : p.Weak) (hb : p b ≠ 0) :
    p = (maximalMinors (replacementChart p b) (replacement_full p hb)).scale (Units.mk0 (p b) hb) := by
  exact (agreeNear_replacement p hb).eq hp (replacementMinors_strong p hb).weak hb

theorem minor_replacement (hp : p.Weak) (hb : p b ≠ 0) (x : Fin r → E) :
    minor (replacementChart p b) x = p x / p b := by
  have he := congrArg (fun q : PluckerCoordinates k E r ↦ q x) (replacement_eq p hp hb)
  rw [eq_div_iff hb, mul_comm]
  exact he.symm

theorem weak_iff_strong : p.Weak ↔ p.Strong := by
  refine ⟨fun hp ↦ ?_, fun hs ↦ hs.weak⟩
  obtain ⟨b,hb⟩ := p.nonzero
  rw [replacement_eq p hp hb]
  exact (maximalMinors_strong _ _).scale _

theorem replacementChart_eq_chart {n : ℕ} (q : PluckerCoordinates k E (n+1)) (hq : q.Weak)
    {c : Fin (n+1) → E} (hc : q c ≠ 0) : replacementChart q c = chart q c := by
  have hs := (weak_iff_strong q).mp hq
  funext e i
  rw [← minor_update _ (chart_basis q hs c hc) i e, minor_chart q hs c hc]
  rfl

theorem replacement_independent (hp : p.Weak) {c : Fin r → E} (hb : p b ≠ 0) (hc : p c ≠ 0) :
    rowSpace (replacementChart p b) = rowSpace (replacementChart p c) := by
  cases r with
  | zero => rw [Subsingleton.elim b c]
  | succ n =>
    rw [replacementChart_eq_chart p hp hb, replacementChart_eq_chart p hp hc]
    exact rowSpace_chart_independent p ((weak_iff_strong p).mp hp) b c hb hc

end Applications.Matroid.FieldPlucker

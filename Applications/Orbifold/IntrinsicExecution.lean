import Applications.Orbifold.IntrinsicDistance
import Applications.Orbifold.NumericalExecution

/-! Intrinsic position certificates for finite disk executions. -/
namespace Orbifold.DiskTransport.Numerical
open DiskConnection

/-- Both positions are in the half disk. Each sample uses its own budget. -/
def PositionBound (q : Packet) (p : Pose) : Prop :=
  ‖q.state.position.decode‖ ≤ 1/2 ∧ ‖p.a‖ ≤ 1/2 ∧
    hyperbolicDist q.state.position.decode p.a ≤ (8/3) * (q.error : ℝ)

variable {cs : List Tick} {q : Packet} {r : Result} {p : Pose}

theorem positionBound_of_approx (hp : Approx q p)
    (hq : ‖q.state.position.decode‖ ≤ 1/2) (ha : ‖p.a‖ ≤ 1/2) : PositionBound q p :=
  ⟨hq, ha, half_disk hq ha ((norm_fst_le (q.state.decode - coordinates p)).trans hp)⟩

/-- The empty run has no samples. For the final packet, carry the initial
certificate only when no tick has checked the two radii. -/
theorem run_position (h : run cs q = some r) (hp : Approx q p) :
    List.Forall₂ PositionBound r.samples (endpoints p cs) ∧
    ((cs = [] → ‖q.state.position.decode‖ ≤ 1/2 ∧ ‖p.a‖ ≤ 1/2) → PositionBound r.final (execute p (cs.map Tick.decode))) := by
  induction cs generalizing q r p with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst r
    exact ⟨.nil, fun init => positionBound_of_approx hp (init rfl).1 (init rfl).2⟩
  | cons c cs ih =>
    simp only [run] at h
    cases hs : checkedStep c q with
    | none => simp [hs] at h
    | some s =>
      cases hr : run cs s with
      | none => simp [hs, hr] at h
      | some t =>
        simp [hs, hr] at h
        subst r
        obtain ⟨hs', hn, he⟩ := checkedStep_correct_domain hs hp
        have hb := positionBound_of_approx hs' hn.1 he.1
        obtain ⟨samples, last⟩ := ih hr hs'
        exact ⟨.cons hb samples, fun _ => last (fun _ => ⟨hn.1, he.1⟩)⟩

theorem run_final_position (h : run cs q = some r) (hp : Approx q p) (hne : cs ≠ []) :
    hyperbolicDist r.final.state.position.decode (execute p (cs.map Tick.decode)).a ≤
      (8/3) * (errorAfter cs q.error : ℝ) := by
  rw [← run_error h]
  exact ((run_position h hp).2 (fun eq => (hne eq).elim)).2.2

theorem run_interval_position (c : Tick) {n : ℕ} (hn : 0 < n)
    (h : run (List.replicate n c) q = some r) (hp : Approx q p) :
    hyperbolicDist r.final.state.position.decode
      (c.control.decode.trajectory p (n*(c.duration : ℝ))).a ≤
        (8/3) * (errorAfter (List.replicate n c) q.error : ℝ) := by
  have ne : List.replicate n c ≠ [] := by simp [hn.ne']
  simpa only [execute_replicate] using run_final_position h hp ne

end Orbifold.DiskTransport.Numerical

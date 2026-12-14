import RichPrinciples

/-! Exercise the quantified equations on noncanonical data and a bad candidate table. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

/-- A truth table with two non-one entries rejects, even on an ill-formed sequence. -/
theorem rejects {e h r w : 𝔐.N → 𝔐.N}
    (hr : Holds ![Model.graph e, Model.graph h, Model.graph r, Model.graph w] ![] direct)
    {x y : 𝔐.N} (hx : x ≠ 1) (hy : y ≠ 1) (s k : 𝔐.N) :
    ¬ Reads r ⟪1,⟪x,y⟫⟫ s k := by
  rw [(direct_iff _ _ _ _).mp hr]
  simp [inspect, branch, hx, hy]

/-- The fallback tag includes nonstandard tags. Its bound is the full internal number. -/
theorem fallback {e h r w : 𝔐.N → 𝔐.N}
    (hw : Holds ![Model.graph e, Model.graph h, Model.graph r, Model.graph w] ![] widths)
    {t : 𝔐.N} (ht : 4 < t) (x a b : 𝔐.N) :
    w ⟪t,⟪x,⟪a,b⟫⟫⟫ = x + max (w a) (w b) := by
  rw [(measure_iff _ _ _ _).mp hw]
  have small (i : 𝔐.N) (hi : i ≤ 4) : t ≠ i := (hi.trans_lt ht).ne'
  simp [Layer.atCode, measure, small 0 zero_le, small 1 (by norm_num),
    small 2 (by rw [show (4 : 𝔐.N) = 2 + 2 by norm_num]; exact le_self_add),
    small 3 (by rw [show (4 : 𝔐.N) = 3 + 1 by norm_num]; exact le_self_add), ht.ne']

/-- Totality alone would let the zero function pretend to evaluate every formula. -/
theorem zero_invalid (w : 𝔐.N → 𝔐.N) :
    ¬Holds ![Model.graph (fun _ => (0 : 𝔐.N)), Model.graph w] ![] admissible := by
  intro h
  obtain ⟨_, _, _, he⟩ := (admissible_iff _ _).mp h
  have := he ⟪2,0⟫ 0 0
  norm_num [inspect, branch, Reads] at this

open Model (REC)

/-- The same sequence witnesses failure before and after rewriting its rows.
The bound and trace tests fail separately at each proposed witness. -/
theorem expanded_failure {H : Horizon REC} {E : Evaluation REC}
    (W : Width H) (D : Direct E) {U : Expansion.Unroll REC} (C : Compiler U) :
    ∃ F ∈ REC.funs, (C.f ∘ F) ∈ REC.funs ∧
      let S := ![Model.graph (C.f ∘ F), Model.graph E.r, Model.graph H.h]
      Holds S ![] Sentences.windows ∧
      (∀ X ∈ REC.sets, ¬Holds (X :> S) ![] Sentences.common) ∧
      ∀ b, ¬Holds S ![b] Sentences.bound := by
  obtain ⟨F, hf, hw, hx, hb⟩ := counterexample W D
  have cm := C.mem
  have hi : (C.f ∘ F) ∈ REC.funs := by
    unfold Function.comp
    exact RCA₀.fun_mem
  refine ⟨F, hf, hi, (expanded_finite W D F ![] C).mp ((finite_iff _ _ _ _).mpr hw),
    fun X hX h => hx X hX ((shared_iff _ _ _ _ _).mp ((expanded_shared W D F ![] C X).mpr h)),
    fun b h => ?_⟩
  obtain ⟨i, hi⟩ := hb b
  exact hi.not_gt ((bounded_iff _ _ _ _ _).mp ((expanded_bound W D F ![] C b).mpr h) i)

end ReverseMath.Monitor.Rich.Logic

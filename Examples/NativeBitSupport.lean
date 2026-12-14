import Examples.NativeBitActions
import Examples.NativeBitWordOverlap

/-! Read the sort of a variable from the all-true assignment. This applies to arbitrary checked records. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open OpenInput (two digits paint color)
variable {V : Type} {G : Frame V}

def on : V → Bool := fun _ => true

def read (G : Frame V) (e : IndexTerm V) := num ((prior two).eval (G.env on) e.expression)

theorem positive (w : IndexTerm V) : 1 ≤ digits on w := by
  induction w <;> simp [digits, on]

theorem eval_num (n : Nat) : num (val (.number n)) = n := rfl

theorem step_num (n : Nat) : two.step n = 2 * n + 1 := rfl

theorem other_num (n : Nat) : two.other n = 2 * n + 2 := rfl

theorem next_num (n : Nat) : two.next n = 2 * (2 * n + 1) := rfl

theorem base_one (G : Frame V) (w : IndexTerm V) (h : read G w = digits on w) :
    num (G.env on w.base) = 1 := by
  induction w with
  | var v => exact h
  | successor w ih | double w ih =>
    apply ih
    simp only [read, IndexTerm.expression, eval_s, eval_d, digits] at *
    all_goals simp only [eval_num, step_num, other_num] at h; omega

theorem read_key (x : Key G) : read G x.nf = digits on x.nf := by
  have h := (prior_valid two (fun _ h => h.elim) x.law _ (G.fits on)).2
  exact congrArg num (h.symm.trans (x.value on))

theorem read_item (p : Item G) : num ((prior two).eval (G.env on) (normal p.key.nf p.origin)) =
    paint (digits on p.key.nf) (color on p.origin) := by
  have h := (prior_valid two (fun _ h => h.elim) p.law _ (G.fits on)).2
  exact congrArg num (h.symm.trans (p.value on))

theorem origin_payload (p : Item G) {v : V} (e : p.origin = some v) : 2 ≤ num (G.env on v) := by
  have h := read_item p
  rw [e] at h
  change num (G.env on v) = 2 * digits on p.key.nf + _ at h
  have := positive p.key.nf
  omega

theorem is_step (p : Item G) (e : p.origin = none) : ∃ w, p.key.nf = .successor w := by
  have h := read_item p
  have t := read_key p.key
  rw [e] at h
  cases k : p.key.nf with
  | successor w => exact ⟨_,rfl⟩
  | var v | double v =>
    rw [k] at t h
    unfold read at t
    simp only [normal, eval_t, t, eval_num, next_num, color, Bool.toNat_false, paint] at h
    omega
end SquareKit.NativeBit.Reflection.Telescope.Computed

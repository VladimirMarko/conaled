import SquareKit.PartialSpine.Zip

/-! Binary zip observes the left constructor first, including when neither
input has any available labels. -/

set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.PartialSpine

universe u v
variable {α : Type u} {β : Type v}

def zipLeft : PartialSpine α → PartialSpine β → PartialSpine (α × β)
  | .bottom, _ => .bottom
  | .nil, _ => .nil
  | .cons _ _, .bottom => .bottom
  | .cons _ _, .nil => .nil
  | .cons a s, .cons b t => .cons (a,b) (zipLeft s t)

/-- The first shorter input determines completion, with ties decided on the left. -/
theorem view_zipLeft (s : PartialSpine α) (t : PartialSpine β) :
    view (zipLeft s t) = ((view s).1.zip (view t).1,
      if (view s).1.length ≤ (view t).1.length then (view s).2 else (view t).2) := by
  induction s generalizing t with
  | bottom | nil => simp [zipLeft, view]
  | cons a s ih => cases t <;> simp [zipLeft, view, ih]

theorem zipLeft_mono_left (t : PartialSpine β) :
    Monotone (fun s : PartialSpine α => zipLeft s t) := by
  intro s u h
  induction h generalizing t with
  | bottom => exact bot_le
  | nil => exact le_rfl
  | cons a _ ih =>
    cases t with
    | bottom | nil => exact le_rfl
    | cons b t => exact Below.cons (a,b) (ih t)

theorem zipLeft_mono_right (s : PartialSpine α) :
    Monotone (zipLeft (β := β) s) := by
  intro t u h
  induction h generalizing s with
  | bottom => cases s <;> first | exact le_rfl | exact bot_le
  | nil => exact le_rfl
  | cons b _ ih =>
    cases s with
    | bottom | nil => exact le_rfl
    | cons a s => exact Below.cons (a,b) (ih s)

noncomputable section
namespace Observations
open Order IdealCompletion

private def atLeft (s : PartialSpine α) : Observations β → Observations (α × β) :=
  extend (fun t => Ideal.principal (zipLeft s t))

private theorem atLeft_mono (J : Observations β) :
    Monotone (fun s : PartialSpine α => atLeft s J) :=
  fun _ _ h => extend_mono_interpreter
    (principal_monotone.comp (zipLeft_mono_right _))
    (principal_monotone.comp (zipLeft_mono_right _))
    (fun t => principal_monotone (zipLeft_mono_left t h)) J

def zipLeft (I : Observations α) (J : Observations β) : Observations (α × β) :=
  extend (fun s => atLeft s J) I

theorem zipLeft_left_continuous (J : Observations β) :
    ScottContinuous (fun I : Observations α => zipLeft I J) :=
  extend_scottContinuous (atLeft_mono J)

theorem zipLeft_right_continuous (I : Observations α) :
    ScottContinuous (zipLeft (β := β) I) :=
  extend_param_scottContinuous (fun J s => atLeft s J) atLeft_mono
    (fun s => extend_scottContinuous (principal_monotone.comp (zipLeft_mono_right s))) I

theorem mem_zipLeft (I : Observations α) (J : Observations β) (q : PartialSpine (α × β)) :
    q ∈ zipLeft I J ↔ ∃ s ∈ I, ∃ t ∈ J, q ≤ PartialSpine.zipLeft s t := by
  change q ∈ sSup ((fun s => atLeft s J) '' (I : Set (PartialSpine α))) ↔ _
  rw [mem_sSup _ (I.nonempty.image _) (I.directed.mono_comp (atLeft_mono J))]
  constructor
  · rintro ⟨_, ⟨s,hs,rfl⟩, hq⟩
    exact ⟨s,hs,(mem_extend_principal _ (zipLeft_mono_right s) J q).mp hq⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨atLeft s J, ⟨s,hs,rfl⟩, (mem_extend_principal _ (zipLeft_mono_right s) J q).mpr h⟩

private theorem enough (σ : Stream' α) (t : PartialSpine β) {n : Nat}
    (h : (view t).1.length < n) :
    PartialSpine.zipLeft (openPrefix (σ.take n)) t = PartialSpine.zipStream σ t := by
  induction t generalizing σ n with
  | bottom => cases n <;> rfl
  | nil => cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ => rfl
  | cons b t ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      exact congrArg (PartialSpine.cons (σ 0,b)) (ih σ.tail (Nat.lt_of_succ_lt_succ h))

/-- One extra label on the left allows observation of a completed right end. -/
theorem zipLeft_stream (σ : Stream' α) (J : Observations β) :
    zipLeft (stream σ) J = zipStream σ J := by
  apply SetLike.ext
  intro q
  rw [mem_zipLeft, mem_zipStream]
  constructor
  · rintro ⟨s, ⟨n,hs⟩, t, ht, h⟩
    refine ⟨t,ht,?_⟩
    let k := max n ((view t).1.length + 1)
    rw [← enough σ t (n := k) (Nat.le_max_right _ _)]
    exact le_trans h (zipLeft_mono_left t (le_trans hs (openPrefix_take_mono σ (Nat.le_max_left _ _))))
  · rintro ⟨t,ht,h⟩
    refine ⟨_,stream_observes_prefix σ ((view t).1.length + 1), t, ht, ?_⟩
    rw [enough σ t (Nat.lt_succ_self _)]
    exact h

end Observations
end
end SquareKit.PartialSpine

import Examples.BranchingBound

/-! Majority from the same program over meet and join. -/
namespace Branching.Vote
set_option autoImplicit false
set_option warningAsError true

variable {V : Type}

def dual (x y : Term Unit V) := change () (branch (change () x) (change () y))

def vote : Term Unit (Fin 3) :=
  dual (branch (.var 0) (.var 1))
    (dual (branch (.var 1) (.var 2)) (branch (.var 2) (.var 0)))

def either (p : (Bool → Bool) → Bool) : Model Unit Bool :=
  {bit p with combine := Bool.or}

theorem zero : Fits 0 vote := by
  unfold vote dual
  repeat' first | apply fits_change | apply fits_branch | simp [Fits]

def maj (v : Fin 3 → Bool) : Bool :=
  (v 0 && v 1) || (v 1 && v 2) || (v 2 && v 0)

theorem near : SquareKit.LocalAgreement.Near (k := 2) maj := by
  unfold SquareKit.LocalAgreement.Near
  decide

theorem interpretation (p q : (Bool → Bool) → Bool) (v : Fin 3 → Bool) :
    (bit p).eval v vote = maj v ∧ (either q).eval v vote = maj v := by
  have e : ∀ u : Fin 3 → Bool, (bit (fun _ => true)).eval u vote = maj u ∧
      (either (fun _ => true)).eval u vote = maj u := by decide
  exact e v

theorem shared (p q : (Bool → Bool) → Bool) : Joint (bit p) (either q) (k := 2) vote := by
  intro v x i h
  apply Prod.ext
  · change (bit p).eval (Prod.fst ∘ v) vote = x.1
    rw [(interpretation p q _).1]
    exact near _ _ i fun j ne => congrArg Prod.fst (h j ne)
  · change (either q).eval (Prod.snd ∘ v) vote = x.2
    rw [(interpretation p q _).2]
    exact near _ _ i fun j ne => congrArg Prod.snd (h j ne)

theorem finite (R : Bool → Bool → Prop) (p q : (Bool → Bool) → Bool) :
    Preserves R (bit p) (either q) 1048576 ↔ AllDepths R (bit p) (either q) := by
  have h : bound 2 0 Bool Bool = 1048576 := by
    simp [bound,gap]
  rw [← h]
  exact joint_cutoff _ _ _ (by decide) vote (shared p q) zero

end Branching.Vote

namespace Branching.Vote
open SquareKit.DependentTheoryMaps
set_option autoImplicit false
set_option warningAsError true

variable {V : Type}

/-- When change is identity, a binder can still implement negation.
The selected observation samples the new variable at true. -/
def observed : Model Unit Bool where
  change _ := id
  combine := Bool.and
  inspect f := !f true

def negate (t : Term Unit V) : Term Unit V :=
  bindOne (branch (.var (.inl 0)) (Expr.rename Sum.inr t))

def inspected : Term Unit (Fin 3) :=
  let test := fun i j => negate (branch (.var i) (.var j))
  negate (branch (test 0 1) (branch (test 1 2) (test 2 0)))

theorem fits_negate {t : Term Unit V} {n : Nat} (h : Fits n t) :
    Fits (n+1) (negate t) :=
  fits_bind (fits_branch (by simp [Fits]) ((rename _ _ _).mpr h))

theorem two : Fits 2 inspected := by
  unfold inspected
  repeat' first | apply fits_negate | apply fits_branch | simp [Fits]

theorem joint : Joint observed observed (k := 2) inspected := by
  have e : ∀ v : Fin 3 → Bool, observed.eval v inspected = maj v := by decide
  intro v x i h
  apply Prod.ext
  · exact (e _).trans (near _ _ i fun j ne => congrArg Prod.fst (h j ne))
  · exact (e _).trans (near _ _ i fun j ne => congrArg Prod.snd (h j ne))

private theorem selects (t : Term Unit V) (h : Fits 0 t) :
    ∃ i, ∀ ρ : V → Bool, ρ i = false → observed.eval ρ t = false := by
  induction t with
  | var i => exact ⟨i, fun _ he => he⟩
  | @app V s xs ih =>
    rw [Fits] at h
    cases s with
    | inspect => exact (Nat.not_succ_le_zero 0 (h (0 : Fin 1)).1).elim
    | change =>
      obtain ⟨i, hi⟩ := ih (0 : Fin 1) (h _).2
      cases i with
      | inl j => exact j.elim0
      | inr i => exact ⟨i, fun ρ e => hi (Sum.elim Fin.elim0 ρ) e⟩
    | binary =>
      obtain ⟨i, hi⟩ := ih (0 : Fin 2) (h _).2
      cases i with
      | inl j => exact j.elim0
      | inr i =>
        refine ⟨i, fun ρ e => ?_⟩
        exact (congrArg (fun b => b && observed.eval (Sum.elim Fin.elim0 ρ) (xs (1 : Fin 2)))
          (hi (Sum.elim Fin.elim0 ρ) e)).trans (Bool.false_and _)

theorem no_zero (t : Term Unit (Fin 3)) (h : Fits 0 t) :
    ¬ Joint observed observed (k := 2) t := by
  obtain ⟨i, hi⟩ := selects t h
  intro g
  let v : Fin 3 → Bool × Bool := fun j => if j = i then (false, false) else (true, true)
  have bad := congrArg Prod.fst (g v (true, true) i (by intro j ne; simp [v, ne]))
  exact Bool.false_ne_true ((hi (Prod.fst ∘ v) (by simp [v])).symm.trans bad)

theorem decide_observed (R : Bool → Bool → Prop) [DecidableRel R]
    (vs : List (Inputs R)) (hv : ∀ x, x ∈ vs) :
    search R observed observed [()] vs (bound 2 2 Bool Bool) = none ↔
      AllDepths R observed observed :=
  decision _ _ _ (by decide) inspected joint two [()] vs (by simp) hv

end Branching.Vote

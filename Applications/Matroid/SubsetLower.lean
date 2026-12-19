import Applications.Matroid.SubsetWork

/-! Verify lower bounds on suffix charges using only local inequalities. -/
set_option autoImplicit false
namespace Applications.Matroid.SubsetOrder

variable {E : Type} {n : Nat} (p : E ≃ Fin n) (step : List E → Nat → Nat)
    (extra : Extra E) (bound : Nat → Nat)

def ValidLower :=
  ∀ m ∈ List.range (2^n),
    (members p m = [] → bound m = 0) ∧
    ∀ x ∈ members p m, bound m ≤
      step (members p m) (extra x (members p (erase p m x)) (bound (erase p m x)))

instance : Decidable (ValidLower p step extra bound) := by
  unfold ValidLower
  infer_instance

theorem lower {total : List E → Nat → Nat} (law : Charges step extra total)
    (h : ValidLower p step extra bound) (xs : List E) {m : Nat} (hm : m < 2^n)
    (hp : xs.Perm (members p m)) : bound m ≤ score total xs := by
  induction xs generalizing m with
  | nil =>
    rw [(h m (List.mem_range.mpr hm)).1 hp.symm.eq_nil]
    exact Nat.zero_le _
  | cons x xs ih =>
    have hx := hp.mem_iff.mp List.mem_cons_self
    have tail := (hp.trans (cons_erase p hx).symm).cons_inv
    have smaller := ih (lt_trans (erase_lt p hx) hm) tail
    rw [score,law.combine,law.common.perm hp,(law.each x).perm tail]
    exact ((h m (List.mem_range.mpr hm)).2 x hx).trans
      (law.common.mono _ _ _ ((law.each x).mono _ _ _ smaller))

theorem lower_solve {total : List E → Nat → Nat} (law : Charges step extra total)
    (h : ValidLower p step extra bound) :
    bound (2^n-1) ≤ (solve p step extra).value := by
  have opt := solve_charged p law
  rw [opt.exact_value]
  exact lower p step extra bound law h _ (Nat.sub_lt (Nat.two_pow_pos n) (by decide)) opt.perm

end Applications.Matroid.SubsetOrder

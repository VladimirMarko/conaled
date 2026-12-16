import SquareKit.RightPowers

/-! Finite separations for the two binary strategies and isolated squaring. -/

namespace RightPowers
namespace Trial

def loose (a v : Fin 3) : Fin 3 := if a = 2 && v = 1 then 1 else 0

theorem loose_prefix : Prefix loose := (admitted_iff _).mp (by decide)

theorem loose_failure :
    loose (loose 2 2) 1 ≠ loose 2 (loose 2 1) := by decide

def orbit (a v : Fin 3) : Fin 3 := if a = 2 && v = 1 then 2 else 0

theorem orbit_powers : Powers orbit := by
  apply (check_powers _).mpr
  unfold Local
  decide

theorem orbit_failure : ¬ Alternative orbit := by
  intro h
  exact (by decide : orbit (orbit 2 1) 1 ≠ orbit 2 (orbit 1 1)) (h 2 1)

def marked (x y : Fin 3) : Fin 3 :=
  if y = 0 then 0 else if y = 1 then (if x = 1 then 1 else 0)
  else if x = 1 then 0 else 1

theorem marked_alt : Alternative marked := by unfold Alternative; decide

theorem marked_failure : ¬ Powers marked := by
  intro h
  exact (by decide : marked (run marked 2 0 2) (run marked 2 2 2) ≠ run marked 2 (2+1+0) 2)
    (h 2 0 2)

def cycle (x y : Fin 4) : Fin 4 :=
  if y = 3 then 3 else if x = 3 then (if y = 0 then 0 else 3)
  else ⟨(x.val + y.val) % 3, by omega⟩

theorem cycle_alt : Alternative cycle := by unfold Alternative; decide

theorem cycle_powers : Powers cycle := by
  apply (check_powers _).mpr
  unfold Local
  decide

/-- Use the table as multiplication only in this comparison. -/
theorem cycle_ppow : @PNatPowAssoc (Fin 4) ⟨cycle⟩ (@positive (Fin 4) ⟨cycle⟩) :=
  (@ppow_iff (Fin 4) ⟨cycle⟩).mp cycle_powers

theorem cycle_generated (v a b c : Fin 4)
    (ha : Generated cycle v a) (hb : Generated cycle v b) (hc : Generated cycle v c) :
    cycle (cycle a b) c = cycle a (cycle b c) :=
  powers_iff_generated.mp cycle_powers v a b c ha hb hc

theorem cycle_failure : ¬ Prefix cycle := by
  intro h
  exact (by decide : cycle 3 (run cycle 1 2 1) ≠ run cycle 1 3 3) (h 3 1 2)

end Trial
end RightPowers

namespace RightPowers.Trial

def splitPower (a v : Fin 3) : Fin 3 := if a = 2 && v != 0 then 1 else 0

theorem split_squares : Squares splitPower := by
  apply (check_squares _).mpr
  decide

theorem split_failure : ¬ Powers splitPower := by
  intro h
  exact (by decide : splitPower (run splitPower 2 0 2) (run splitPower 2 1 2) ≠
    run splitPower 2 (1+1+0) 2) (h 2 0 1)

end RightPowers.Trial
